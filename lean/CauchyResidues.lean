import Std

/-!
# Residue counts for Hankel determinants

Arithmetic lemmas for Sections 2–4 of
*Hankel determinants of reciprocal arithmetic progressions in lowest terms*
by New Kingbol. The file uses only Lean's standard library.

The final commands report the axioms used by each of the eleven proofs.
-/

namespace LocalRanks

namespace CauchyResidues

/-- Twice the contribution of one residue class to the valuation
of a Cauchy minor. The inputs count selected rows and columns. -/
def cost (x y : Nat) : Int :=
  (x : Int) * (x - (1 : Int)) + (y : Int) * (y - (1 : Int)) - 2 * x * y

theorem classCost (x y : Nat) :
    cost x y + 2 * (min x y : Nat) =
      (x - y + (y - x) : Nat) * ((x - y + (y - x) : Nat) - (1 : Int)) := by
  unfold cost
  rcases Nat.le_total x y with h|h
  · rw [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h, Nat.zero_add, Int.natCast_sub h]
    grind
  · rw [Nat.min_eq_right h, Nat.sub_eq_zero_of_le h, Nat.add_zero, Int.natCast_sub h]
    grind

theorem classBound (x y : Nat) :
    0 ≤ cost x y + 2 * (min x y : Nat) ∧
    (cost x y + 2 * (min x y : Nat) = 0 ↔ x ≤ y+1 ∧ y ≤ x+1) := by
  rw [classCost]
  by_cases small : x-y+(y-x) ≤ 1
  · have h : x-y+(y-x) = 0 ∨ x-y+(y-x) = 1 := by omega
    rcases h with hz|hz <;> rw [hz] <;> norm_cast <;> omega
  · have h : 0 < ((x-y+(y-x) : Nat) : Int) := by omega
    have h' : 0 < ((x-y+(y-x) : Nat) : Int) - 1 := by omega
    have pos := Int.mul_pos h h'
    omega

/-- Once the whole class has been matched up to its capacity, any
extension of those pairs retains the one-point discrepancy bound. -/
theorem saturated (X Y x y : Nat) (balance : X ≤ Y+1 ∧ Y ≤ X+1)
    (rows : min X Y ≤ x ∧ x ≤ X) (cols : min X Y ≤ y ∧ y ≤ Y) :
    cost x y + 2 * (min X Y : Nat) = 0 := by
  have eq : min X Y = min x y := by omega
  rw [eq]
  exact (classBound x y).2.mpr (by omega)

/-- Count the overlap of the two remainder intervals for the Hilbert matrix. -/
theorem intervalDefect (m d : Nat) (hd : 0 < d) :
    m - (d * (m/d) + (2*(m%d)-d)) = min (m%d) (d-m%d) := by
  have := Nat.mod_add_div m d
  have := Nat.mod_lt m hd
  omega

def defect (m d : Nat) := min (m%d) (d-m%d)

theorem oneThird (m d : Nat) (hd : 0 < d) (hm : d ≤ m) :
    3 * defect m d ≤ m := by
  have h := Nat.mod_add_div m d
  have lo : 1 ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hm)
  have mul := Nat.mul_le_mul_left d lo
  unfold defect
  omega

/-- Choosing an odd prime d = 2u+1 in this identity attains the floor bound. -/
theorem sharpFamily (u : Nat) :
    defect (3*u+1) (2*u+1) = (3*u+1)/3 := by
  have eq : 3*u+1 = u+(2*u+1) := by omega
  have red : (3*u+1) % (2*u+1) = u := by
    rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold defect
  rw [red]
  omega

/-- A prime-power layer contributes to the j-th largest invariant
factor exactly when the central interval contains no multiple. -/
theorem centralInterval (m d j : Nat) (hd : 0 < d) (hj : 1 ≤ j) (jm : j ≤ m) :
    j ≤ defect m d ↔ ¬ ∃ t : Nat, m-j+1 ≤ d*t ∧ d*t < m+j := by
  have rem := Nat.mod_add_div m d
  have bound := Nat.mod_lt m hd
  have next : d*(m/d+1) = d*(m/d)+d := Nat.mul_succ _ _
  unfold defect
  constructor
  · rintro h ⟨t,lo,hi⟩
    by_cases low : t ≤ m/d
    · have := Nat.mul_le_mul_left d low
      omega
    · have := Nat.mul_le_mul_left d (show m/d+1 ≤ t by omega)
      omega
  · intro missing
    have past : ¬ (m-j+1 ≤ d*(m/d) ∧ d*(m/d) < m+j) :=
      fun h => missing ⟨_, h⟩
    have future : ¬ (m-j+1 ≤ d*(m/d+1) ∧ d*(m/d+1) < m+j) :=
      fun h => missing ⟨_, h⟩
    omega

/-- At dimension d + floor(d/2), the outermost possible nontrivial
layer is attained at exactly one modulus, d. -/
theorem uniqueLayer (d t : Nat) (hd : 2 ≤ d) (ht : 0 < t)
    (hm : t ≤ d + d/2) :
    d/2 ≤ defect (d + d/2) t ↔ t = d := by
  let m := d + d/2
  have eq : m = d + d/2 := rfl
  change d/2 ≤ defect m t ↔ t = d
  constructor
  · intro h
    unfold defect at h
    have split := Nat.mod_add_div m t
    have lower : 1 ≤ m/t := (Nat.le_div_iff_mul_le ht).mpr (by simpa using hm)
    have one : m/t = 1 := by
      apply Classical.byContradiction
      intro ne
      have := Nat.mul_le_mul_left t (show 2 ≤ m/t by omega)
      omega
    rw [one, Nat.mul_one] at split
    omega
  · rintro rfl
    have red : m % t = t/2 := by
      rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    unfold defect
    rw [red]
    omega

/-- The overlap of two complete progressions, with their residual
intervals displaced by s modulo t. -/
def capacity (m t s : Nat) : Nat :=
  t * (m / t) + (m % t - s) + (m % t + s - t)

theorem shiftedOverlap (m t s : Nat) (ht : 0 < t) (hs : s < t) :
    capacity m t s + min (defect m t) (min s (t-s)) = m := by
  have hm := Nat.mod_add_div m t
  have hr := Nat.mod_lt m ht
  unfold capacity defect
  omega

/-- A centered interval meets the translate m+s+tℤ precisely when
it reaches one of the two closest representatives. -/
theorem translateWindow (m t s k : Nat) (hs : s < t) (hk : k ≤ m) :
    min s (t-s) ≤ m-k ↔
      ∃ z : Int, (k : Int) ≤ (m : Int) + s + t*z ∧
        (m : Int) + s + t*z ≤ 2*(m : Int)-k := by
  constructor
  · intro h
    by_cases r : s ≤ m-k
    · exact ⟨0, by rw [Int.mul_zero]; omega, by rw [Int.mul_zero]; omega⟩
    · refine ⟨-1, ?_, ?_⟩ <;> rw [Int.mul_neg_one] <;> omega
  · rintro ⟨z,hz,hh⟩
    by_cases hz' : 0 ≤ z
    · have := Int.mul_nonneg (show (0 : Int) ≤ t by omega) hz'
      omega
    · have h := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega)
        (show (0 : Int) ≤ t by omega)
      rw [Int.mul_neg_one] at h
      omega

/-- The k-th denominator receives this prime-power layer exactly
when one of the two progressions meets the interval [k, 2m-k]. -/
theorem capacityWindow (m t s k : Nat) (hk : 1 ≤ k) (hm : k ≤ m) (hs : s < t) :
    k ≤ capacity m t s ↔
      (∃ u : Nat, k ≤ t*u ∧ t*u ≤ 2*m-k) ∨
      (∃ z : Int, (k : Int) ≤ (m : Int) + s + t*z ∧
        (m : Int) + s + t*z ≤ 2*(m : Int)-k) := by
  have ht : 0 < t := by omega
  have eq := shiftedOverlap m t s ht hs
  have cent := centralInterval m t (m-k+1) ht (by omega) (by omega)
  rw [show m-(m-k+1)+1 = k by omega, show m+(m-k+1) = 2*m-k+1 by omega] at cent
  simp only [Nat.lt_succ_iff] at cent
  have hit : (∃ u : Nat, k ≤ t*u ∧ t*u ≤ 2*m-k) ↔ defect m t ≤ m-k := by
    rw [← Classical.not_not (a := ∃ u : Nat, k ≤ t*u ∧ t*u ≤ 2*m-k), ← cent]
    omega
  rw [hit, ← translateWindow m t s k hs hm]
  clear cent hit
  generalize defect m t = x at *
  generalize min s (t-s) = y at *
  omega

#print axioms classCost
#print axioms classBound
#print axioms saturated
#print axioms intervalDefect
#print axioms oneThird
#print axioms sharpFamily
#print axioms centralInterval
#print axioms uniqueLayer
#print axioms shiftedOverlap
#print axioms translateWindow
#print axioms capacityWindow

end CauchyResidues

end LocalRanks

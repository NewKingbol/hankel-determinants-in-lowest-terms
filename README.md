# Hankel determinants of reciprocal arithmetic progressions in lowest terms

**New Kingbol**

[Read the paper (PDF)](paper/hankel-determinants-in-lowest-terms.pdf) · [LaTeX source](paper/hankel-determinants-in-lowest-terms.tex) · [Lean proofs](lean/CauchyResidues.lean)

For coprime positive integers $a,b$, the paper determines the reduced numerator and denominator of

$$
D_m(a,b) = \det\left(\frac{1}{b+a(i+j)}\right)_{0\le i,j<m}.
$$

The numerator depends only on the step $a$ and the order $m$. Taking $a=p$ prime, $b=1$ and $m=n+1$ gives Paul Barry's conjectured formula for the Hankel transform of $1/(pn+1)$. The two sequences correspond to $p=2$ and $p=3$. [OEIS A122249](https://oeis.org/A122249) · [OEIS A122251](https://oeis.org/A122251)

Sections 3–5 describe the denominators using nested intervals, determine the least common denominator of all minors of each order, and give the Smith invariant factors after clearing the matrix by a single scalar.

## Lean formalization

The Lean file contains eleven proofs using the Lean 4 standard library. It formalizes the local arithmetic in the following table. The paper supplies the proofs of the determinant evaluations, the simultaneous matching construction, and the Smith form.

| Paper | Lean declarations | Scope |
| --- | --- | --- |
| §2, equation (4), and §4 | `classCost`, `classBound`, `saturated` | Contribution of one residue class, its lower bound and the equality case |
| §3, equation (7) | `shiftedOverlap`, `centralInterval`, `translateWindow`, `capacityWindow` | Overlap of the two residue intervals and the centered interval criterion after the shift is fixed |
| Supplementary Hilbert matrix identities | `intervalDefect`, `oneThird`, `sharpFamily`, `uniqueLayer` | Distance to the nearest multiple, a sharp bound and uniqueness at the extremal layer |

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
lean -DwarningAsError=true lean/CauchyResidues.lean
```

The `lean-toolchain` file pins Lean 4.37.1. The final `#print axioms` commands report the dependencies of all eleven proofs.

## Build the paper

The LaTeX source includes the figure and bibliography. With [Tectonic](https://tectonic-typesetting.github.io/) installed, run

```sh
mkdir -p build
tectonic --outdir build paper/hankel-determinants-in-lowest-terms.tex
```

## Citation

New Kingbol. *Hankel determinants of reciprocal arithmetic progressions in lowest terms*. Preprint, 2026. [Citation metadata](CITATION.cff)

## AI assistance

OpenAI Codex (model `gpt-6.3-astra`) assisted with developing the proofs, preparing the manuscript, and writing the Lean code.

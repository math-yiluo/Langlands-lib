import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.SplitComponent

/-!
# The structure of `GL_n(ℝ)`, `GL_n(ℂ)` and `U(p, q)` as linear real reductive groups

Wallach, *Real Reductive Groups I* (1988), Examples 2.1.2 (printed pp. 42–43) and
Examples 2.2.3 (printed p. 49), identify for the general linear groups the fixed subgroup
`K` of the Cartan involution, the Lie algebra, the standard split component `S = exp 𝔰`
(2.2.1–2.2.2, printed p. 48) and the group
`⁰G = {g | χ(g)² = 1 for every continuous χ : G → ℝˣ}`, and observe `G = ⁰G` for the other
classical groups of 2.1.2, among them `U(p, q)`. This module states these identifications
for the instances `glReal n`, `glComplex n` (module
`Langlands.Representation.RealReductive.Instances.GeneralLinear`), `unitaryGroup n p` and
`clozelNoncompactUnitary n` (module `Langlands.Representation.RealReductive.Instances.Unitary`)
as the proposition `GeneralLinearStructureStatement`:

* `GL_n(ℝ)`: `K = O(n)`, `⁰G = {g | |det g| = 1}`, `S` the positive real scalar matrices and
  Lie algebra all of `M_n(ℝ)`;
* `GL_n(ℂ)`: `K = U(n)`, `⁰G = {g | |det g| = 1}`, `S` the positive real scalar matrices and
  Lie algebra all of `M_n(ℂ)`, as a real Lie algebra;
* `U(p, q)`, and `U(n - 1, 1)` on the carrier of the noncompact real place of the Clozel
  unitary groups: `⁰G = G`.

The module states the proposition and does not prove it.
-/

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The structure of `GL_n(ℝ)`, `GL_n(ℂ)` and `U(p, q)` as linear real reductive groups**
(Wallach 1988, Examples 2.1.2, printed pp. 42–43, and Examples 2.2.3, printed p. 49). For
every `n : ℕ`:

* (a) for `glReal n`: `g` is fixed by the Cartan involution if and only if `gᵀ g = 1`
  (`K = O(n)`); `g ∈ ⁰G` if and only if `|det g| = 1`; `g` lies in the standard split
  component if and only if `g = r • 1` for a real `r > 0`; the Lie algebra is all of
  `M_n(ℝ)`;
* (b) for `glComplex n`: `g ∈ K` if and only if `g* g = 1` (`K = U(n)`); `g ∈ ⁰G` if and only
  if `‖det g‖ = 1`; `g` lies in the standard split component if and only if `g = r • 1` for a
  real `r > 0`; the Lie algebra is all of `M_n(ℂ)`, as a real Lie algebra;
* (c) for every `p : ℕ`, `⁰G` of `unitaryGroup n p` (`U(p, n - p)`, and `U(n)` for `n ≤ p`) is
  the whole group;
* (d) `⁰G` of `clozelNoncompactUnitary n` (`U(n - 1, 1)`) is the whole group.

Every item is asserted for every `n`, including `n = 0`. -/
def GeneralLinearStructureStatement : Prop :=
  ∀ n : ℕ,
    -- (a) `GL_n(ℝ)`
    ((∀ g : Langlands.GeneralLinear n ℝ,
        g ∈ (glReal n).maximalCompact ↔
          (g : Matrix (Fin n) (Fin n) ℝ).transpose * (g : Matrix (Fin n) (Fin n) ℝ) = 1) ∧
      (∀ g : Langlands.GeneralLinear n ℝ,
        g ∈ (glReal n).zeroGroup ↔ |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1) ∧
      (∀ g : Langlands.GeneralLinear n ℝ,
        g ∈ (glReal n).splitComponent ↔
          ∃ r : ℝ, 0 < r ∧ (g : Matrix (Fin n) (Fin n) ℝ) = r • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      (glReal n).lieAlgebra = ⊤) ∧
    -- (b) `GL_n(ℂ)`
    ((∀ g : Langlands.GeneralLinear n ℂ,
        g ∈ (glComplex n).maximalCompact ↔
          (g : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (g : Matrix (Fin n) (Fin n) ℂ) = 1) ∧
      (∀ g : Langlands.GeneralLinear n ℂ,
        g ∈ (glComplex n).zeroGroup ↔ ‖(g : Matrix (Fin n) (Fin n) ℂ).det‖ = 1) ∧
      (∀ g : Langlands.GeneralLinear n ℂ,
        g ∈ (glComplex n).splitComponent ↔
          ∃ r : ℝ, 0 < r ∧ (g : Matrix (Fin n) (Fin n) ℂ) = r • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (glComplex n).lieAlgebra = ⊤) ∧
    -- (c) `U(p, q)`, `q = n - p`
    (∀ p : ℕ, (unitaryGroup n p).zeroGroup = ⊤) ∧
    -- (d) `U(n - 1, 1)` on the carrier of the noncompact real place
    (clozelNoncompactUnitary n).zeroGroup = ⊤

end Langlands.RealReductive

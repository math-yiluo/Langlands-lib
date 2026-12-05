import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms

/-! # Complex conjugation of cohomological automorphic finite parts

Let `GG` be the similitude group of a central simple unitary datum `D` with Harris charts `C`.
The predicate `IsCohomologicalAutomorphicFinitePart D C j πf ρ i` (module
`Langlands.Shimura.Unitary.SimilitudeCohomologicalForms`) depends on the embedding
`j : L → ℂ` through which the finite part `πf` and the coefficient system `ρ`, both over `L`,
are complexified. This file states that the predicate is preserved when `j` is replaced by its
complex conjugate `c ∘ j` (`CohomologicalFinitePartConjugationStatement`): complex conjugation
of automorphic forms carries an occurrence for `j` to an occurrence for `c ∘ j`, and the
relative Lie algebra cohomology of the conjugate module is the complex conjugate of the
original cohomology.

The statement lets a finite part found through one complex embedding be used with the
conjugate embedding, as in the normalization of Clozel's unramified comparison
(*Représentations galoisiennes associées aux représentations automorphes autoduales de
`GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2). The file states the result and does not prove it.
See `CohomologicalFinitePartConjugationStatement.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **Complex conjugation of cohomological automorphic finite parts.** For every field `L` of
characteristic zero with an embedding `j : L → ℂ`, every representation `πf` of `GG(𝔸_f)` on an
`L`-vector space `V`, every algebraic representation `ρ` of `GG ×_ℚ L` on an `L`-vector space
`W` and every degree `i`: if `πf` is a cohomological automorphic finite part in degree `i` with
coefficients `ρ` through `j` (`IsCohomologicalAutomorphicFinitePart D C j πf ρ i`), then it is
one through the complex conjugate embedding `c ∘ j`, with `c` the complex conjugation
`starRingEnd ℂ`. -/
def CohomologicalFinitePartConjugationStatement : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (j : L →+* ℂ)
    (V : Type) [AddCommGroup V] [Module L V]
    (πf : Representation L D.rationalInvolution.FiniteAdelicPoints V)
    (W : Type) [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) (i : ℕ),
    D.IsCohomologicalAutomorphicFinitePart C j πf ρ i →
      D.IsCohomologicalAutomorphicFinitePart C ((starRingEnd ℂ).comp j) πf ρ i

end Langlands.Shimura.CentralSimpleUnitaryData

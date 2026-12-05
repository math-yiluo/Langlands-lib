import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Langlands.Shimura.Coefficients.RegularHighestWeight

/-! # Rational coefficient systems extending Clozel's coefficient system

Let `D` be a central simple unitary datum over the CM field `F` with Harris charts `C`, and let
`wt` be a regular highest weight of `GL_{r+1}` over `F`. Clozel's coefficient system for `wt`
(`HarrisSignatureCharts.IsClozelCoefficient`) is a finite-dimensional irreducible representation
of the matrix model `∏_τ U(p_τ, q_τ)` of the real points of the unitary group. This file states
that it is the restriction of an algebraic representation of the similitude group defined over
a number field (`ClozelRationalCoefficientStatement`): there is a number field `K₀ ⊆ ℂ` such that
over every number field `K` containing `K₀` (compatibly with the embeddings into `ℂ`) there is
an algebraic representation `ρ` of the similitude group over `K`, absolutely irreducible and of
regular highest weight, whose complex real-points representation restricts to a Clozel
coefficient system for `wt` and on which the real scalars act through an integral power.

In Clozel's similitude transfer (*Représentations galoisiennes associées aux représentations
automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §§5.2–5.3: printed p. 134
after (5.5) for the field of definition, p. 135 for (5.7), pp. 138–139 before (5.18), and p. 143
after (5.33)) the coefficient system of the unitary group is extended to a rational
representation of the similitude group, which is then taken over a number field containing a
field of definition of the finite part. The file states the result
and does not prove it. See `HarrisTaylorCMClozelRationalCoefficientStatement.md`.
-/

noncomputable section

open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

attribute [local instance 100] LieRing.ofAssociativeRing

open NumberField _root_.Algebra
open Langlands.Global.ArchimedeanGL (EmbeddingIndex)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

/-- **Rational coefficient systems extending Clozel's coefficient system.** For every highest
weight `wt : EmbeddingIndex F → Fin (r + 1) → ℤ` of `GL_{r+1}` over `F` that is strictly
decreasing at every embedding index, there are a number field `K₀` and an embedding
`j₀ : K₀ → ℂ` such that for every number field `K` with an embedding `j : K → ℂ` and a field
embedding `ι : K₀ → K` with `j ∘ ι = j₀` there are a finite-dimensional `K`-vector space `W` and
an algebraic representation `ρ` of the similitude group `GG ×_ℚ K` on `W` such that

* `ρ` is irreducible over the algebraic closure of `K`;
* `ρ` has regular highest weight (`AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ`);
* the real scalars `t ∈ ℝˣ` act on `ℂ ⊗_{K,j} W`, through the chart representation
  `cmHarrisRealCoefficientRep D C ρ` of the matrix model of `GG(ℝ)`, by `t ^ w` for one integer
  `w`;
* the restriction of `cmHarrisRealCoefficientRep D C ρ` to the matrix model
  `∏_τ U(p_τ, q_τ)` of the unitary group, with some representation `ξ` of
  `∏_τ 𝔤𝔩_{r+1}(ℂ)`, is a Clozel coefficient system for `wt`
  (`HarrisSignatureCharts.IsClozelCoefficient`). -/
def ClozelRationalCoefficientStatement : Prop :=
  ∀ wt : EmbeddingIndex F → Fin (r + 1) → ℤ, (∀ i, StrictAnti (wt i)) →
  ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀) (j₀ : K₀ →+* ℂ),
  ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) (ι : K₀ →+* K), j.comp ι = j₀ →
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Module.Finite K W)
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W),
    Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))) ∧
    Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ ∧
    letI : Algebra K ℂ := j.toAlgebra
    (∃ w : ℤ, ∀ t : ℝˣ, cmHarrisRealCoefficientRep D C ρ
        ((harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).scalarSimilitude t) =
      ((t : ℝ) : ℂ) ^ w • LinearMap.id) ∧
    ∃ ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W),
      C.IsClozelCoefficient wt
        ((cmHarrisRealCoefficientRep D C ρ).comp
          (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitaryInclusion) ξ

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

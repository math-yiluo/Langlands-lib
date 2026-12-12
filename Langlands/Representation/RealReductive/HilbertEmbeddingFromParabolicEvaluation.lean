import Langlands.Representation.RealReductive.HarishChandraHilbertEmbedding
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicFrobenius
import Langlands.Representation.RealReductive.NormalizedInductionOfAdmissible
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # The Hilbert embedding furnished by a parabolic evaluation -/

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private noncomputable abbrev HC (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G) :=
  harishChandraSpace R π.toFrechet

/-- A nonzero covariant evaluation into an admissible unitary Levi
representation with imaginary split exponent gives an isometric group
embedding into normalized induction. -/
def HilbertEmbeddingFromParabolicEvaluationStatement : Prop :=
  R.IsInnerType →
    ∀ (π : HilbertRepresentation.{v, w} G) (σ : HilbertRepresentation.{v, w'} P.zeroLeviSubgroup)
      (ν : P.ComplexDual),
      π.IsIrreducible → π.IsUnitary → σ.IsUnitary →
      IsAdmissibleLC σ.action P.zeroLevi.maximalCompact →
      (∀ X : P.splitPart, (ν X).re = 0) →
      ∀ S : HC R π →ₗ[ℂ] HC P.zeroLevi σ, S ≠ 0 →
        (∀ (k : P.zeroLevi.maximalCompact) (y : HC R π),
          S (harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y) =
            harishChandraKAction P.zeroLevi σ.toFrechet k (S y)) →
        (∀ (X : P.zeroLevi.lieAlgebra) (y : HC R π),
          S (harishChandraLieAction R π.toFrechet
            ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra X) y) =
            harishChandraLieAction P.zeroLevi σ.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] X) (S y)) →
        (∀ (X : P.splitPart) (y : HC R π),
          S (harishChandraLieAction R π.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) =
            (ν X + (P.rho X : ℂ)) • S y) →
        (∀ (X : R.lieAlgebra), (X : 𝔸) ∈ P.nilradical →
          ∀ y, S (harishChandraLieAction R π.toFrechet ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0) →
        let induced := P.normalizedInduction σ ν
        ∃ e : π.Space →ₗᵢ[ℂ] induced.Space, ∀ g y,
          e (π.action g y) = induced.action g (e y)

set_option maxHeartbeats 800000 in
theorem hilbertEmbeddingFromParabolicEvaluation :
    HilbertEmbeddingFromParabolicEvaluationStatement.{u, v, w, w'} P := by
  intro hR π σ ν hπirr hπunit hσunit hσadm hν S hS hK hM hA hN induced
  let X := GKModule.ofRepresentation π.toFrechet
    (harishChandraKAction R π.toFrechet) (harishChandraLieAction R π.toFrechet)
    (isHarishChandraModuleOf_harishChandra R π.toFrechet)
  have hindAdm : IsAdmissibleLC induced.action R.maximalCompact :=
    P.normalizedInductionOfAdmissible σ ν hσadm
  have hindUnit : induced.IsUnitary := P.isUnitary_normalizedInduction σ ν hR hσunit hν
  obtain ⟨T, hT, hker, _⟩ := P.parabolicFrobenius σ ν X S normalizedInductionSmoothComparison
    hindAdm hK hM hA hN
  have hTne : T ≠ 0 := by
    intro ht
    have he : T.ker = ⊤ := by rw [ht, LinearMap.ker_zero]
    exact hS (LinearMap.ker_eq_top.mp (top_unique (he ▸ hker)))
  exact harishChandraHilbertEmbedding 𝔸 G R π induced
    (R.isAdmissible_of_isIrreducible_isUnitary π hπirr hπunit) hindAdm
    hπunit hindUnit hπirr T hTne hT.1 hT.2

end Langlands.RealReductive.ParabolicPair

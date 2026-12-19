import Langlands.Endoscopy.Weighted.PinnedJordan
import Langlands.GroupScheme.IntegralModel.BaseChange
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.InnerAutomorphism

/-! # From a pinned model automorphism to the twisted chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison

universe u v w

/-- The algebraic automorphism at a twisted point, using an origin with action `β`. -/
def chartAutomorphism {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {X : Type v} (B : TwistedSpace (rationalPoints G) X) (o : X) (β : Aut G) (ξ : X) : Aut G :=
  ⟨β.asIso ≪≫ G.innerIso ((B.chart o).symm ξ)⟩

/-- The pinned automorphism `τ` acts on the model. Over the extension it differs
from the original action `β` by the inner automorphism of an integral point. -/
structure PinnedModelData {F : Type u} [Field F] [ValuativeRel F]
    (E : Type u) [Field E] [Algebra F E] [ValuativeRel E]
    [(valuation F).HasExtension (valuation E)]
    (G : GroupScheme (Spec (CommRingCat.of F))) (M : IntegralModel ↥𝒪[F] F G)
    [TopologicalSpace (rationalPoints G)] {X : Type v} (B : TwistedSpace (rationalPoints G) X)
    (U : TwistedUnit B) (β τ : Aut G) (t : rationalPoints (baseChanged F E G)) : Prop where
  level : U.K = M.integralPoints
  action : ∀ x, rationalPoints.map β.asIso.hom x = B.ad U.origin x
  integral : Nonempty (M.Iso M τ.asIso)
  correction : t ∈ (M.baseChange ↥𝒪[E] E).integralPoints
  pinned : (GroupScheme.baseChange (Spec.algebraMap F E)).mapIso τ.asIso =
    (GroupScheme.baseChange (Spec.algebraMap F E)).mapIso β.asIso ≪≫ (baseChanged F E G).innerIso t

/-- The correction cocycle is central. The pinned chart admits the integral
subgroup, and every point of the twisted unit induces a model automorphism. -/
def PinnedModelStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [ValuativeRel F] [ValuativeRel E]
    [(valuation F).HasExtension (valuation E)]
    (G : GroupScheme (Spec (CommRingCat.of F))) (M : IntegralModel ↥𝒪[F] F G)
    [TopologicalSpace (rationalPoints G)] {X : Type v} (B : TwistedSpace (rationalPoints G) X)
    (U : TwistedUnit B) (β τ : Aut G) (t : rationalPoints (baseChanged F E G)),
    PinnedModelData E G M B U β τ t →
    (∀ ξ, let α := chartAutomorphism B U.origin β ξ
          (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) ∧
          (U.test B ξ ≠ 0 → ∃ f : M.Hom M α.asIso.hom, IsIso f.hom)) ∧
    (∀ σ : E ≃ₐ[F] E, rationalConjugate F E G σ t * t⁻¹ ∈ Subgroup.center _) ∧
    ∀ {C : Type w} [Group C] (φ : C →* MulAut (rationalPoints (baseChanged F E G))) (θ : C),
      (∀ y, φ θ y = rationalPoints.map
        ((GroupScheme.baseChange (Spec.algebraMap F E)).map τ.asIso.hom) y) →
      HasChartSubgroup E G (φ θ) t U.K ∧
      ∀ (p a b : ℕ), 0 < a → p.Coprime a → θ ^ a = 1 → 0 < b → p.Coprime b →
        (∀ σ : E ≃ₐ[F] E, (rationalConjugate F E G σ t * t⁻¹) ^ b = 1) →
        IsPinnedChart E G φ B U.origin t θ p a b

end Langlands.Endoscopy.Weighted

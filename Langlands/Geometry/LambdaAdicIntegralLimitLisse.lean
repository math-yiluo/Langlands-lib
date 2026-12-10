import Langlands.Geometry.LambdaAdicIntegralExtensionPullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ConstructibleDerivedAdicComplete

/-!
# Local freeness of the integral limit of a lisse reduction system

For a lisse reduction system `S` on a scheme `X`, the integral limit
`(integralLimit P X).obj S` (the inverse limit of the levels `ν^* S_n ⊗ 𝒪_E` over the condensed
coefficient ring `𝒪_{E,X}`) is a locally free module object
(`isLocallyFree_integralLimit_of_isLisseReductionSystem`). This is the local freeness part of
Bhatt–Scholze, *The pro-étale topology for schemes*, Lemma 6.8.2 and Proposition 6.8.4(1).
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open EtaleCoefficientUniverseLift EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
variable (P : CoefficientPresentation ℓ 𝒪 K)

/-- The level functor of the realization is the universe lift, followed by the comparison
`ν^*` from étale to pro-étale sheaves and the extension to integral coefficients. -/
theorem integralLevel_eq_proEtaleIntegralExtension (X : Scheme.{u}) :
    integralLevel P X = sheafLift 𝒪 X ⋙
      ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (LiftRing 𝒪)) X ⋙
        proEtaleIntegralExtension P X :=
  rfl

/-- If the lifted tower `S`, carried to the pro-étale site and pulled back along a weakly étale
`g : Z ⟶ X`, is the standard tower of free reductions of rank `r`, then the pullback of the
integral limit of `S` along `g` is free. -/
theorem isFree_upperStar_integralLimit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    (hℓ : ℓ = ringChar (ResidueField 𝒪)) {X Z : Scheme.{u}} (g : Z ⟶ X) [WeaklyEtale g]
    (r : ℕ) (S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪)
    (τ : S ⋙ sheafLift 𝒪 X ⋙ ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (LiftRing 𝒪)) X ⋙
        ProEtale.upperStar (ModuleCat.{u + 1} (LiftRing 𝒪)) g ≅ liftedQuotientTower 𝒪 Z r) :
    Mod.IsFree (integralRing P Z)
      ((ProEtale.CondensedRing.upperStar (Profinite.integersRingObj ℓ P.stage) g).obj
        ((integralLimit P X).obj S)) := by
  obtain ⟨n, ⟨e⟩⟩ := isFree_limit_liftedQuotientTower P Z hℓ r
  refine ⟨n, ⟨?_ ≪≫ e⟩⟩
  refine preservesLimitIso
    (ProEtale.CondensedRing.upperStar (Profinite.integersRingObj ℓ P.stage) g)
    (S ⋙ integralLevel P X) ≪≫ lim.mapIso ?_
  exact Functor.isoWhiskerLeft
      (S ⋙ sheafLift 𝒪 X ⋙ ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (LiftRing 𝒪)) X)
      (proEtaleIntegralExtensionUpperStarIso P g) ≪≫
    Functor.isoWhiskerRight τ (proEtaleIntegralExtension P Z)

/-- **Bhatt–Scholze, Lemma 6.8.2 and Proposition 6.8.4(1), local freeness.** The integral limit
`lim_n ν^* S_n ⊗ 𝒪_E` of a lisse reduction system `S` is a locally free module over the
condensed coefficient ring `𝒪_{E,X}`. -/
theorem isLocallyFree_integralLimit_of_isLisseReductionSystem [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    (hℓ : ℓ = ringChar (ResidueField 𝒪)) {X : Scheme.{u}} {S : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (hS : IsLisseReductionSystem S) :
    ProEtale.IsLocallyFree (integralRing P X) ((integralLimit P X).obj S) := by
  obtain ⟨C, hC⟩ := exists_lisseChart_towerCover hS
  refine ⟨C, fun i ↦ ?_⟩
  have : WeaklyEtale (C.f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ C.mem₀ (Presieve.ofArrows.mk i)
  obtain ⟨r, ⟨τ⟩⟩ := hC i
  exact (ProEtale.CondensedRing.isFree_mapMod_iff (Profinite.integersRingObj ℓ P.stage)
    (C.f i) _).2 (isFree_upperStar_integralLimit P hℓ (C.f i) r S τ)

end Langlands.Geometry.LambdaAdicRealization

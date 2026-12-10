import Langlands.Geometry.LambdaAdicComparisonInputs
import Langlands.Geometry.LambdaAdicAmbientBoundedReduction
import Langlands.Geometry.LambdaAdicIntegralExtensionPullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ConstructibleDerivedAdicComplete

/-!
# Bounded constructibility of lisse realizations

The integral inverse limit is locally finite free by compatible trivialization
of the reduction system. Degree-zero rationalization then gives constructibility.
-/

universe u

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry
open EtaleCoefficientUniverseLift EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz

private theorem isLocallyFree_integralLimit {ℓ : ℕ} [Fact ℓ.Prime]
    {𝒪 K : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [Field K] [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)
    (hℓ : ℓ = ringChar (IsLocalRing.ResidueField 𝒪))
    {X : Scheme.{u}} {L : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} (hL : IsLisseReductionSystem L) :
    ProEtale.IsLocallyFree (integralRing P X) ((integralLimit P X).obj L) := by
  obtain ⟨C, hC⟩ := exists_lisseChart_towerCover hL
  refine (ProEtale.isLocallyFree_iff _).mpr ⟨C, fun i ↦ ?_⟩
  obtain ⟨r, ⟨e⟩⟩ := hC i
  have : WeaklyEtale (C.f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ C.mem₀ (.mk i)
  let F := ProEtale.CondensedRing.upperStar (Profinite.integersRingObj.{u} ℓ P.stage) (C.f i)
  let L' := L ⋙ sheafLift 𝒪 X ⋙
    ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (LiftRing 𝒪)) X
  have eTower : (L ⋙ integralLevel P X) ⋙ F ≅
      liftedQuotientTower 𝒪 (C.X i) r ⋙ proEtaleIntegralExtension P (C.X i) :=
    Functor.isoWhiskerLeft L' (proEtaleIntegralExtensionUpperStarIso P (C.f i)) ≪≫
      Functor.isoWhiskerRight e (proEtaleIntegralExtension P (C.X i))
  exact (isFree_limit_liftedQuotientTower P (C.X i) hℓ r).of_iso
    ((preservesLimitIso F (L ⋙ integralLevel P X)) ≪≫ HasLimit.isoOfNatIso eTower).symm

/-- The ambient rational realization of a lisse reduction system is bounded constructible. -/
theorem ambientBounded : AmbientBoundedStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ _ P X S
  exact ambientBounded_of_integralLocallyFree P S.obj
    (isLocallyFree_integralLimit P hℓ S.property)

end Langlands.Geometry.LambdaAdicRealization

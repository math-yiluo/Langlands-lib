import Langlands.Geometry.LambdaAdicCoherentComparisonInputs
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.WeaklyEtaleBaseChange
import WeilConjectures.SixFunctors.ProEtale.UpperStarPreservesLimits

/-!
# The canonical λ-adic pullback comparison is an isomorphism

The pro-étale pullback of integral module objects preserves the limit of the integral levels.
The other factors of the canonical comparison are functorial images of isomorphisms.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

-- Use the same small-hom localization as the statement of the comparison.
noncomputable local instance (priority := 30000) canonicalPullbackDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- The pro-étale pullback of integral module objects preserves small limits over qcqs schemes. -/
theorem preservesLimitsOfSize_integralUpperStar {X Y : Scheme.{u}} (f : Y ⟶ X)
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] :
    PreservesLimitsOfSize.{u + 1, u + 1} (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f) := by
  have := ProEtale.preservesLimitsOfSize_upperStar_ab f
  let e := upperStarForgetIso (Profinite.integersRingObj.{u} ℓ P.stage) f
  have : PreservesLimitsOfSize.{u + 1, u + 1}
      (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f ⋙ Mod.forget (integralRing P Y)) :=
    preservesLimits_of_natIso e
  exact preservesLimits_of_reflects_of_preserves _ (Mod.forget (integralRing P Y))

set_option maxHeartbeats 600000 in
/-- The canonical pullback comparison at a tower is an isomorphism over qcqs schemes. -/
theorem isIso_ambientPullbackMap_app {X Y : Scheme.{u}} (f : Y ⟶ X)
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (S : ℕᵒᵖ ⥤ EtaleDerivedSections.ModuleSheaf X 𝒪) :
    IsIso ((ambientPullbackMap P f).app S) := by
  have := preservesLimitsOfSize_integralUpperStar P f
  have : PreservesLimitsOfSize.{0, 0} (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f) :=
    preservesLimitsOfSize_shrink _
  have limitComparison : IsIso (limit.post (S ⋙ integralLevel P X)
      (upperStar (Profinite.integersRingObj.{u} ℓ P.stage) f)) := inferInstance
  simp only [ambientPullbackMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, limitPostNatTrans_app, Functor.whiskeringRight_obj_obj]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_))
  · exact NatIso.inv_app_isIso _ _
  · exact Functor.map_isIso _ _
  · exact Functor.map_isIso _ _
  · have levelComparison :=
      (lim.mapIso (Functor.isoWhiskerLeft S (integralLevelUpperStarIso P f))).isIso_hom
    exact Functor.map_isIso _ _

/-- Pullback commutes with the canonical λ-adic realization of lisse reduction systems. -/
theorem canonicalPullbackIsIso : CanonicalPullbackIsIsoStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ _ _ P _ _ _ X Y f S
  have : CompactSpace X.base.left := QuasiCompact.compactSpace_of_compactSpace X.base.hom
  have : CompactSpace Y.base.left := QuasiCompact.compactSpace_of_compactSpace Y.base.hom
  have : QuasiSeparatedSpace X.base.left := quasiSeparatedSpace_of_quasiSeparated X.base.hom
  have : QuasiSeparatedSpace Y.base.left := quasiSeparatedSpace_of_quasiSeparated Y.base.hom
  exact isIso_ambientPullbackMap_app P f.left S.obj

end Langlands.Geometry.LambdaAdicRealization

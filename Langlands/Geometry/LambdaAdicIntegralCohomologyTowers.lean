import Langlands.Geometry.LambdaAdicIntegralCohomologyScalars
import Langlands.Geometry.LambdaAdicLisseRanks
import Langlands.Geometry.LisseReductionStalk
import Langlands.Cohomology.EtaleFiniteness.ProperProof

/-!
# The tower comparison for integral direct-image cohomology
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz

attribute [local instance 30000] cohomologyPullbackReductionDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K]
  [Algebra 𝒪 K] (P : CoefficientPresentation ℓ 𝒪 K)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local notation "H[" X "," i "]" => DerivedCategory.singleFunctor _ 0 ⋙
  integralPushforwardCohomology P X i
set_option quotPrecheck false in
local notation "D[" X "," S "]" => (S).obj ⋙ integralLevel P (X).base.left
set_option quotPrecheck false in
local notation "E[" X "," i "," S "]" => (S).obj ⋙ cohomology (X).base.left 𝒪 i

omit [IsSepClosed Ω] in
/-- Realizing a lisse system as integral module objects preserves the epimorphic transitions. -/
theorem epi_integralLevel_transition (X : SeparatedFiniteType Ω)
    (S : LisseSystems 𝒪 X.base.left) (n : ℕ) :
    Epi (D[X, S].map (homOfLE n.le_succ).op) := by
  have : Epi (S.obj.map (homOfLE n.le_succ).op) := lisseTransition_epi S.property n
  have : (levelTail P X.base.left).IsLeftAdjoint := (levelTailAdjunction P X.base.left).isLeftAdjoint
  simp only [integralLevel_eq, Functor.comp_map]
  infer_instance

/-- The natural map from the lift of limit étale cohomology to the limit of integral
cohomology of the levels. -/
def integralTowerLevelMap (X : SeparatedFiniteType Ω) (i : ℕ) :
    ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        (Functor.whiskeringRight _ _ _).obj (cohomology X.base.left 𝒪 i) ⋙ lim ⋙ stageLift P ⟶
      ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        (Functor.whiskeringRight _ _ _).obj (integralLevel P X.base.left ⋙ H[X, i]) ⋙ lim :=
  Functor.whiskerLeft (ObjectProperty.ι _)
    (Functor.whiskerLeft ((Functor.whiskeringRight _ _ _).obj (cohomology X.base.left 𝒪 i))
        (preservesLimitNatIso (stageLift P)).hom ≫
      Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map
        (integralLevelCohomologyMap P X i)) lim)

theorem integralTowerLevelMap_app_π (X : SeparatedFiniteType Ω) (i : ℕ)
    (S : LisseSystems 𝒪 X.base.left) (n : ℕᵒᵖ) :
    (integralTowerLevelMap P X i).app S ≫ limit.π (D[X, S] ⋙ H[X, i]) n =
      (stageLift P).map (limit.π E[X, i, S] n) ≫ (integralLevelCohomologyMap P X i).app (S.obj.obj n) := by
  simp only [integralTowerLevelMap, Functor.whiskerLeft_app, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskeringRight_obj_obj, ObjectProperty.ι_obj,
    preservesLimitNatIso_hom_app, lim_map, Category.assoc]
  let τ := Functor.whiskerLeft S.obj (integralLevelCohomologyMap P X i)
  exact (congrArg (fun m ↦ (preservesLimitIso (stageLift P) E[X, i, S]).hom ≫ m)
    (limMap_π τ n)).trans (preservesLimitIso_hom_π_assoc (stageLift P) E[X, i, S] n _)

/-- The map from cohomology of the realized tower limit to the limit of cohomology
induced by the tower projections. -/
def integralTowerProjectionMap (X : SeparatedFiniteType Ω) (i : ℕ) :
    ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        integralLimit P X.base.left ⋙ H[X, i] ⟶
      ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        (Functor.whiskeringRight _ _ _).obj (integralLevel P X.base.left ⋙ H[X, i]) ⋙ lim :=
  Functor.whiskerLeft (ObjectProperty.ι _ ⋙
    (Functor.whiskeringRight _ _ _).obj (integralLevel P X.base.left)) (limitPostNatTrans H[X, i])

omit [IsSepClosed Ω] in
theorem integralTowerProjectionMap_app_π (X : SeparatedFiniteType Ω) (i : ℕ)
    (S : LisseSystems 𝒪 X.base.left) (n : ℕᵒᵖ) :
    (integralTowerProjectionMap P X i).app S ≫ limit.π (D[X, S] ⋙ H[X, i]) n =
      H[X, i].map (limit.π D[X, S] n) :=
  limit.post_π _ _ _

theorem isIso_integralTowerLevelMap_app (X : SeparatedFiniteType Ω)
    [CompactSpace X.base.left] [QuasiSeparatedSpace X.base.left] (i : ℕ)
    (hU : LevelUnitsIso P Ω) (S : LisseSystems 𝒪 X.base.left) :
    IsIso ((integralTowerLevelMap P X i).app S) := by
  let τ := Functor.whiskerLeft S.obj (integralLevelCohomologyMap P X i)
  have h (n : ℕᵒᵖ) : IsIso (τ.app n) :=
    isIso_integralLevelCohomologyMap_app P X i (S.obj.obj n) (hU X S n)
  have := NatIso.isIso_of_isIso_app τ
  exact IsIso.comp_isIso' (inferInstance : IsIso (preservesLimitIso (stageLift P) E[X, i, S]).hom)
    (Functor.map_isIso lim τ)

/-- The linear comparison for towers, when the canonical cohomology projection map
is invertible. -/
def integralTowerCohomologyIso (X : SeparatedFiniteType Ω)
    [CompactSpace X.base.left] [QuasiSeparatedSpace X.base.left] (i : ℕ)
    (hU : LevelUnitsIso P Ω)
    (hπ : ∀ S : LisseSystems 𝒪 X.base.left, IsIso (limit.post D[X, S] H[X, i])) :
    ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        (Functor.whiskeringRight _ _ _).obj (cohomology X.base.left 𝒪 i) ⋙ lim ⋙ stageLift P ≅
      ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X.base.left)) ⋙
        integralLimit P X.base.left ⋙ H[X, i] := by
  haveI : IsIso (integralTowerLevelMap P X i) := by
    have (S : LisseSystems 𝒪 X.base.left) := isIso_integralTowerLevelMap_app P X i hU S
    exact NatIso.isIso_of_isIso_app _
  haveI : IsIso (integralTowerProjectionMap P X i) := by
    have (S : LisseSystems 𝒪 X.base.left) : IsIso ((integralTowerProjectionMap P X i).app S) := hπ S
    exact NatIso.isIso_of_isIso_app _
  exact asIso (integralTowerLevelMap P X i) ≪≫ (asIso (integralTowerProjectionMap P X i)).symm

theorem integralTowerCohomologyIso_hom_comp_projection (X : SeparatedFiniteType Ω)
    [CompactSpace X.base.left] [QuasiSeparatedSpace X.base.left] (i : ℕ) (hU : LevelUnitsIso P Ω)
    (hπ : ∀ S : LisseSystems 𝒪 X.base.left, IsIso (limit.post D[X, S] H[X, i])) :
    (integralTowerCohomologyIso P X i hU hπ).hom ≫ integralTowerProjectionMap P X i =
      integralTowerLevelMap P X i := by
  have (S : LisseSystems 𝒪 X.base.left) : IsIso ((integralTowerProjectionMap P X i).app S) := hπ S
  have := NatIso.isIso_of_isIso_app (integralTowerProjectionMap P X i)
  simp only [integralTowerCohomologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact (congrArg ((integralTowerLevelMap P X i) ≫ ·)
    (asIso (integralTowerProjectionMap P X i)).inv_hom_id).trans (Category.comp_id _)

theorem integralTowerCohomologyIso_hom_app_π (X : SeparatedFiniteType Ω)
    [CompactSpace X.base.left] [QuasiSeparatedSpace X.base.left] (i : ℕ) (hU : LevelUnitsIso P Ω)
    (hπ : ∀ S : LisseSystems 𝒪 X.base.left, IsIso (limit.post D[X, S] H[X, i]))
    (S : LisseSystems 𝒪 X.base.left) (n : ℕᵒᵖ) :
    (integralTowerCohomologyIso P X i hU hπ).hom.app S ≫ H[X, i].map (limit.π D[X, S] n) =
      (stageLift P).map (limit.π E[X, i, S] n) ≫ (integralLevelCohomologyMap P X i).app (S.obj.obj n) := by
  have h := NatTrans.congr_app (integralTowerCohomologyIso_hom_comp_projection P X i hU hπ) S
  exact (congrArg (_ ≫ ·) (integralTowerProjectionMap_app_π P X i S n).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ limit.π (D[X, S] ⋙ H[X, i]) n) h).trans
        (integralTowerLevelMap_app_π P X i S n)))

/-- On a proper scheme all the integral cohomology groups of a lisse system's levels are finite. -/
theorem finite_integralLevelCohomology [IsNoetherianRing 𝒪]
    [Finite (IsLocalRing.ResidueField 𝒪)] (X : SeparatedFiniteType Ω) [IsProper X.base.hom]
    (hU : LevelUnitsIso P Ω) (S : LisseSystems 𝒪 X.base.left) (n : ℕᵒᵖ) (i : ℕ) :
    Finite (H[X, i].obj (D[X, S].obj n)) := by
  have : CompactSpace X.base.left := (quasiCompact_iff_compactSpace X.base.hom).1 inferInstance
  have : QuasiSeparatedSpace X.base.left := quasiSeparatedSpace_of_quasiSeparated X.base.hom
  have := Langlands.Cohomology.properEtaleFiniteness X.base.hom 𝒪 (S.obj.obj n)
    (LisseReductionStalk.isFiniteLocallyConstant S.property n.unop) i
  have : Finite ((cohomology X.base.left 𝒪 i ⋙ stageLift P).obj (S.obj.obj n)) :=
    inferInstanceAs (Finite (ULift.{u + 1} ((cohomology X.base.left 𝒪 i).obj (S.obj.obj n))))
  have := isIso_integralLevelCohomologyMap_app P X i (S.obj.obj n) (hU X S n)
  exact Finite.of_equiv _ (asIso ((integralLevelCohomologyMap P X i).app (S.obj.obj n))).toLinearEquiv.toEquiv

end Langlands.Geometry.LambdaAdicRealization

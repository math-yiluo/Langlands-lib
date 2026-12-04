import Langlands.CategoryTheory.RightDerivedUnitIsIso
import Langlands.Correspondence.Laumon.ChartSpecializationRestriction
import Langlands.Correspondence.Laumon.TraitSpecializationLocalization
import Langlands.Correspondence.Laumon.ChartSpecializationCone
import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.FourierStrictTargetLocalization
import Langlands.Correspondence.Laumon.StrictlyHenselianDerivedSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.ClosedUpperShriek

/-!
# The geometric generic fibre comparison on the origin trait is invertible

Let `k` be a finite field and `Λ` a commutative condensed coefficient ring. For every complex `D`
on the punctured origin trait `η`, `isIso_traitGenericFibreComparison` shows that
`traitGenericFibreComparison Λ D`, from derived sections of `D` on the geometric generic fibre to
the stalk of the identity-chart nearby cycles of `Dj_! D` at the rational closed point, is an
isomorphism. This is the invertibility half of `IsTraitGenericFibreComparison`.

The comparison is derived coefficient sections applied to two maps. The first is the derived
direct image of `traitGenericFibreUnit Λ D`, which is invertible (`isIso_traitGenericFibreUnit`).
The second is `traitNearbySectionsRestriction`, whose only factor that is not an isomorphism is
the derived direct image of the unit of `L(x ≫ i)^* ⊣ R(x ≫ i)_*` at the rational closed point
`x ≫ i` of the identity chart. The proof shows that derived coefficient sections over the chart
invert this unit.

* Underived. The chart is the spectrum of the strictly henselian local ring `endStrictRing k`
  through `finiteFourierTargetChartIso`, and `x ≫ i` becomes the spectrum of reduction to the
  algebraically closed field of constants `endConstants k`. For a strictly henselian local ring,
  coefficient sections invert the unit of pullback and direct image along a geometric point over
  the closed point (`isIso_coefficientSections_unit`). The lemmas of the section `Transport` move
  this along an open immersion into the spectrum (`isIso_coefficientSections_unit_of_comp`) and
  along an isomorphism of the source point (`isIso_coefficientSections_unit_of_isIso_comp`).
* Derived. `Langlands.DerivedUnit.isIso_rightDerivedFunctor_map_derivedUnit` turns the underived
  statement into the derived one, using the computation
  `derivedUpperStarLowerStarAdjunction_unit_fac` of the derived unit on the homotopy category, the
  identification `lowerStarCompCoefficientSectionsIso` of sections of a direct image, and the
  projectivity of the regular module on the spectrum of a separably closed field.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 60000

namespace Langlands.Henniart.Laumon

section Generic

variable {C D : Type*} [Category C] [Category D] (G : C ⥤ D)

/-- If a functor inverts `a ≫ b` and `b`, it inverts `a`. -/
theorem isIso_map_left_of_isIso_map_comp {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (hb : IsIso (G.map b)) (h : IsIso (G.map (a ≫ b))) : IsIso (G.map a) := by
  rw [G.map_comp] at h
  exact (isIso_comp_right_iff _ _).1 h

/-- If a functor inverts `a ≫ b` and `a`, it inverts `b`. -/
theorem isIso_map_right_of_isIso_map_comp {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (ha : IsIso (G.map a)) (h : IsIso (G.map (a ≫ b))) : IsIso (G.map b) := by
  rw [G.map_comp] at h
  exact (isIso_comp_left_iff _ _).1 h

/-- A functor inverts `a ≫ b` when it inverts `a` and `b`. -/
theorem isIso_map_comp_of_isIso_map {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (ha : IsIso (G.map a)) (hb : IsIso (G.map b)) : IsIso (G.map (a ≫ b)) := by
  rw [G.map_comp]
  infer_instance

/-- A functor inverts `a ≫ r` with `a` invertible when it inverts `r`. -/
theorem isIso_map_comp_of_isIso_left {X Y Z : C} (a : X ⟶ Y) (r : Y ⟶ Z) (ha : IsIso a)
    (hr : IsIso (G.map r)) : IsIso (G.map (a ≫ r)) := by
  rw [G.map_comp]
  infer_instance

/-- A functor inverts `eqToHom h₁ ≫ b ≫ m ≫ n₁ ≫ eqToHom h₂ ≫ n₂` with `b`, `n₁` and `n₂`
invertible when it inverts `m`. -/
theorem isIso_map_eqToHom_comp_comp {V W X Y Y' Y'' Z : C} (h₁ : V = W) (b : W ⟶ X) (m : X ⟶ Y)
    (n₁ : Y ⟶ Y') (h₂ : Y' = Y'') (n₂ : Y'' ⟶ Z) (hb : IsIso b) (hn₁ : IsIso n₁)
    (hn₂ : IsIso n₂) (hm : IsIso (G.map m)) :
    IsIso (G.map (eqToHom h₁ ≫ b ≫ m ≫ n₁ ≫ eqToHom h₂ ≫ n₂)) := by
  rw [G.map_comp, G.map_comp, G.map_comp]
  infer_instance

/-- A functor inverts `a ≫ b ≫ m ≫ c` with `a`, `b` and `c` invertible when it inverts `m`. -/
theorem isIso_map_comp_comp_comp {V W X Y Z : C} (a : V ⟶ W) (b : W ⟶ X) (m : X ⟶ Y)
    (c : Y ⟶ Z) (ha : IsIso a) (hb : IsIso b) (hc : IsIso c) (hm : IsIso (G.map m)) :
    IsIso (G.map (a ≫ b ≫ m ≫ c)) := by
  rw [G.map_comp, G.map_comp, G.map_comp]
  infer_instance

end Generic

section Transport

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option maxHeartbeats 200000 in
/-- Let `t : V ⟶ X`, let `φ : X ⟶ Y` be an open immersion and `s = t ≫ φ`. If coefficient sections
over `Y` invert the unit of `s^* ⊣ s_*`, then coefficient sections over `X` invert the unit of
`t^* ⊣ t_*`. -/
theorem isIso_coefficientSections_unit_of_comp {V X Y : Scheme.{u}} (t : V ⟶ X) (φ : X ⟶ Y)
    [IsOpenImmersion φ] (s : V ⟶ Y) (h : t ≫ φ = s)
    (hs : ∀ N, IsIso ((condensedRingCoefficientSections Λ Y).map
      ((upperStarLowerStarAdjunction Λ s).unit.app N)))
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    IsIso ((condensedRingCoefficientSections Λ X).map
      ((upperStarLowerStarAdjunction Λ t).unit.app M)) := by
  subst h
  let ΓX := condensedRingCoefficientSections Λ X
  let ΓY := condensedRingCoefficientSections Λ Y
  let aφ := upperStarLowerStarAdjunction Λ φ
  let aₜ := upperStarLowerStarAdjunction Λ t
  let aₛ := upperStarLowerStarAdjunction Λ (t ≫ φ)
  let N := ((φ)_*⟦Λ⟧).obj M
  have hc : IsIso aφ.counit := isIso_upperStarLowerStarAdjunction_counit_of_isOpenImmersion Λ φ
  -- The unit of `φ^* ⊣ φ_*` is invertible at `φ_* M`, by the triangle identity.
  have hφN : IsIso (aφ.unit.app N) := by
    have h₁ : aφ.unit.app N ≫ ((φ)_*⟦Λ⟧).map (aφ.counit.app M) = 𝟙 _ :=
      aφ.right_triangle_components M
    have h₂ : IsIso (aφ.unit.app N ≫ ((φ)_*⟦Λ⟧).map (aφ.counit.app M)) :=
      (congrArg IsIso h₁).mpr inferInstance
    exact (isIso_comp_right_iff _ _).1 h₂
  -- The unit of the composite adjunction is conjugate to the unit of `s^* ⊣ s_*`.
  let α := upperStarComp Λ t φ
  have hconj := unit_conjugateEquiv (aφ.comp aₜ) aₛ α.hom N
  have hcomp : IsIso (ΓY.map ((aφ.comp aₜ).unit.app N)) := by
    have hr : IsIso (ΓY.map (aₛ.unit.app N ≫ ((t ≫ φ)_*⟦Λ⟧).map (α.hom.app N))) :=
      isIso_map_comp_of_isIso_map ΓY _ _ (hs N) inferInstance
    have hl := (congrArg (fun x => IsIso (ΓY.map x)) hconj).mpr hr
    exact isIso_map_left_of_isIso_map_comp ΓY _ _ inferInstance hl
  -- Its first factor is the unit of `φ`, invertible at `N`.
  have hcomp' : IsIso (ΓY.map (aφ.unit.app N ≫ ((φ)_*⟦Λ⟧).map (aₜ.unit.app (((φ)^*⟦Λ⟧).obj N)))) :=
    (congrArg (fun x => IsIso (ΓY.map x)) (Adjunction.comp_unit_app aφ aₜ N)).mp hcomp
  have hφ : IsIso (ΓY.map (((φ)_*⟦Λ⟧).map (aₜ.unit.app (((φ)^*⟦Λ⟧).obj N)))) :=
    isIso_map_right_of_isIso_map_comp ΓY _ _ inferInstance hcomp'
  -- Sections of a direct image along `φ` are sections over `X`.
  let e := lowerStarCompCoefficientSectionsIso Λ φ
  have hX : IsIso (ΓX.map (aₜ.unit.app (((φ)^*⟦Λ⟧).obj N))) :=
    (isIso_iff_of_comm_sq (e.hom.naturality (aₜ.unit.app (((φ)^*⟦Λ⟧).obj N)))
      inferInstance inferInstance).1 hφ
  -- Transport along the invertible counit `φ^* φ_* M ⟶ M`.
  have hn := aₜ.unit.naturality (aφ.counit.app M)
  have hn' : ΓX.map (aφ.counit.app M) ≫ ΓX.map (aₜ.unit.app M) =
      ΓX.map (aₜ.unit.app (((φ)^*⟦Λ⟧).obj N)) ≫
        ΓX.map ((((t)^*⟦Λ⟧) ⋙ ((t)_*⟦Λ⟧)).map (aφ.counit.app M)) :=
    (ΓX.map_comp _ _).symm.trans ((congrArg ΓX.map hn).trans (ΓX.map_comp _ _))
  exact (isIso_iff_of_comm_sq hn'.symm inferInstance inferInstance).1 inferInstance

set_option maxHeartbeats 200000 in
/-- Pullback of module objects along an isomorphism of schemes is an equivalence, with inverse
the pullback along the inverse isomorphism. -/
def upperStarEquivalenceOfIsIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] :
    Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y) ≌
      Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X) :=
  CategoryTheory.Equivalence.mk ((g)^*⟦Λ⟧) ((inv g)^*⟦Λ⟧)
    ((upperStarId Λ Y).symm ≪≫ upperStarCongr Λ (IsIso.inv_hom_id g).symm ≪≫
      upperStarComp Λ (inv g) g)
    ((upperStarComp Λ g (inv g)).symm ≪≫ upperStarCongr Λ (IsIso.hom_inv_id g) ≪≫
      upperStarId Λ X)

set_option maxHeartbeats 200000 in
/-- For an isomorphism `g` of schemes, the unit of `g^* ⊣ g_*` on module objects is an
isomorphism. -/
theorem isIso_upperStarLowerStarAdjunction_unit_of_isIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsIso g] : IsIso (upperStarLowerStarAdjunction Λ g).unit := by
  have : ((g)^*⟦Λ⟧).IsEquivalence := (upperStarEquivalenceOfIsIso Λ g).isEquivalence_functor
  exact (upperStarLowerStarAdjunction Λ g).unit_isIso_of_L_fully_faithful

set_option maxHeartbeats 400000 in
/-- Let `ψ : V' ⟶ V` be an isomorphism and `s : V ⟶ Y`. If coefficient sections over `Y` invert
the unit of `(ψ ≫ s)^* ⊣ (ψ ≫ s)_*`, they invert the unit of `s^* ⊣ s_*`. -/
theorem isIso_coefficientSections_unit_of_isIso_comp {V' V Y : Scheme.{u}} (ψ : V' ⟶ V)
    [IsIso ψ] (s : V ⟶ Y)
    (hs : ∀ N, IsIso ((condensedRingCoefficientSections Λ Y).map
      ((upperStarLowerStarAdjunction Λ (ψ ≫ s)).unit.app N)))
    (N : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    IsIso ((condensedRingCoefficientSections Λ Y).map
      ((upperStarLowerStarAdjunction Λ s).unit.app N)) := by
  let ΓY := condensedRingCoefficientSections Λ Y
  let aψ := upperStarLowerStarAdjunction Λ ψ
  let aₛ := upperStarLowerStarAdjunction Λ s
  let a := upperStarLowerStarAdjunction Λ (ψ ≫ s)
  have hψ : IsIso aψ.unit := isIso_upperStarLowerStarAdjunction_unit_of_isIso Λ ψ
  -- The unit of the composite adjunction is conjugate to the unit of `(ψ ≫ s)^* ⊣ (ψ ≫ s)_*`.
  let α := upperStarComp Λ ψ s
  have hconj := unit_conjugateEquiv (aₛ.comp aψ) a α.hom N
  have hcomp : IsIso (ΓY.map ((aₛ.comp aψ).unit.app N)) := by
    have hr : IsIso (ΓY.map (a.unit.app N ≫ ((ψ ≫ s)_*⟦Λ⟧).map (α.hom.app N))) := by
      rw [ΓY.map_comp]
      exact IsIso.comp_isIso' (hs N) inferInstance
    have hl := (congrArg (fun x => IsIso (ΓY.map x)) hconj).mpr hr
    rw [ΓY.map_comp] at hl
    exact (isIso_comp_right_iff _ _).1 hl
  -- Its second factor is the direct image of the invertible unit of `ψ^* ⊣ ψ_*`.
  have hcomp' : IsIso (ΓY.map (aₛ.unit.app N ≫
      ((s)_*⟦Λ⟧).map (aψ.unit.app (((s)^*⟦Λ⟧).obj N)))) :=
    (congrArg (fun x => IsIso (ΓY.map x)) (Adjunction.comp_unit_app aₛ aψ N)).mp hcomp
  rw [ΓY.map_comp] at hcomp'
  exact (isIso_comp_right_iff _ _).1 hcomp'

set_option maxHeartbeats 200000 in
/-- Let `A` be a strictly henselian local ring, `F` an algebraically closed field,
`φ : X ⟶ Spec A` an open immersion, `t : V ⟶ X` and `ψ : Spec F ⟶ V` an isomorphism such that
`ψ ≫ t ≫ φ` hits the closed point. Then coefficient sections over `X` invert the unit of
`t^* ⊣ t_*`. -/
theorem isIso_coefficientSections_unit_of_strictlyHenselianChart
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    {F : Type u} [Field F] [IsAlgClosed F] {V X : Scheme.{u}} (ψ : Spec (.of F) ⟶ V) [IsIso ψ]
    (t : V ⟶ X) (φ : X ⟶ Spec (.of A)) [hφ : IsOpenImmersion φ]
    (hs : (ψ ≫ t ≫ φ) (IsLocalRing.closedPoint F) = IsLocalRing.closedPoint A)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    IsIso ((condensedRingCoefficientSections Λ X).map
      ((upperStarLowerStarAdjunction Λ t).unit.app M)) :=
  isIso_coefficientSections_unit_of_comp Λ t φ (t ≫ φ) rfl
    (isIso_coefficientSections_unit_of_isIso_comp Λ ψ (t ≫ φ)
      (fun N => isIso_coefficientSections_unit Λ (ψ ≫ t ≫ φ) hs N)) M

end Transport

section Derived

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Let `t : V ⟶ X` with projective regular module object on `V`. If coefficient sections over
`X` invert the unit of `t^* ⊣ t_*`, then derived coefficient sections over `X` invert the unit of
the derived adjunction `Lt^* ⊣ Rt_*`. -/
theorem isIso_rightDerivedCoefficientSections_map_derivedUnit {V X : Scheme.{u}} (t : V ⟶ X)
    [Projective (Mod.regular (condensedRingObj Λ V))]
    (ht : ∀ M, IsIso ((condensedRingCoefficientSections Λ X).map
      ((upperStarLowerStarAdjunction Λ t).unit.app M)))
    (F : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsIso ((condensedRingCoefficientSections Λ X).rightDerivedFunctor.map
      ((derivedUpperStarLowerStarAdjunction Λ t).unit.app F)) := by
  have := (upperStarLowerStarAdjunction Λ t).preservesKInjectiveComplexes
  refine Langlands.DerivedUnit.isIso_rightDerivedFunctor_map_derivedUnit ((t)_*⟦Λ⟧)
    (condensedRingCoefficientSections Λ X) (upperStarLowerStarAdjunction Λ t)
    (derivedUpperStarLowerStarAdjunction Λ t)
    (fun Y => (asIso ((t)^*⟦Λ⟧).leftDerivedFunctorCounit).app Y)
    (derivedUpperStarLowerStarAdjunction_unit_fac Λ t) ht ?_ F
  intro Z Z' i hi
  exact Langlands.DerivedUnit.quasiIso_map_of_iso (lowerStarCompCoefficientSectionsIso Λ t) i

omit [IsCommMonObj Λ] in
/-- On the spectrum of a separably closed field, given as a commutative ring with a field
structure, the regular module object is projective. -/
theorem projective_regular_of_isField {F : Type u} [CommRing F] (hF : IsField F)
    (hsep : letI := hF.toField; IsSepClosed F) :
    Projective (Mod.regular (condensedRingObj Λ (Spec (.of F)))) := by
  let := hF.toField
  exact projective_regular_of_isSepClosed (k := F) _

end Derived

section Residue

variable {k : Type u} [Field k]

/-- The geometric special point of the strict trait, written in the field of constants, lies over
the closed point of the strict end ring. -/
theorem fourierStrictClosedPoint_closedPoint :
    fourierStrictClosedPoint k (IsLocalRing.closedPoint (endConstants k)) =
      IsLocalRing.closedPoint (endStrictRing k) := by
  have := isLocalHom_strictConstantsResidueEquiv_symm_comp (κ := k)
  rw [fourierStrictClosedPoint_eq]
  exact IsLocalRing.comap_closedPoint _

end Residue

section Trait

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option maxHeartbeats 400000 in
/-- Over a finite field, coefficient sections over the identity chart invert the unit of
pullback and direct image along its rational closed point. -/
theorem isIso_coefficientSections_traitStrictClosedPoint_unit [Finite k]
    (M : Mod (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι₀ f₀).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι₀ f₀).total)) :
    IsIso ((condensedRingCoefficientSections Λ (traitNearbyModel ι₀ f₀).total).map
      ((upperStarLowerStarAdjunction Λ
        (traitStrictClosedPoint (k := k) ≫ (traitNearbyModel ι₀ f₀).i)).unit.app M)) := by
  have := isAlgClosed_endConstants k
  have : IsIso (CommRingCat.ofHom (strictConstantsResidueEquiv k).symm.toRingHom) :=
    (strictConstantsResidueEquiv k).symm.toCommRingCatIso.isIso_hom
  let ψ := Spec.map (CommRingCat.ofHom (strictConstantsResidueEquiv k).symm.toRingHom)
  have h : ψ ≫ (traitStrictClosedPoint (k := k) ≫ (traitNearbyModel ι₀ f₀).i) ≫
      (finiteFourierTargetChartIso k).hom = fourierStrictClosedPoint k :=
    congrArg (ψ ≫ ·) (finiteFourierTargetPoint_comp_chartIso k)
  exact isIso_coefficientSections_unit_of_strictlyHenselianChart Λ ψ
    (traitStrictClosedPoint (k := k) ≫ (traitNearbyModel ι₀ f₀).i)
    (finiteFourierTargetChartIso k).hom (hφ := @IsOpenImmersion.of_isIso _ _ _ (finiteFourierTargetChartIso k).isIso_hom)
    ((congrArg (fun g => g (IsLocalRing.closedPoint (endConstants k))) h).trans
      (fourierStrictClosedPoint_closedPoint (k := k))) M

set_option maxHeartbeats 400000 in
/-- Over a finite field, derived coefficient sections over the identity chart invert the unit of
derived pullback and direct image along its rational closed point. -/
theorem isIso_rightDerivedCoefficientSections_traitStrictClosedPoint_unit [Finite k]
    (F : DΛ[Λ, (traitNearbyModel ι₀ f₀).total]) :
    IsIso ((condensedRingCoefficientSections Λ (traitNearbyModel ι₀ f₀).total).rightDerivedFunctor.map
      ((derivedUpperStarLowerStarAdjunction Λ
        (traitStrictClosedPoint (k := k) ≫ (traitNearbyModel ι₀ f₀).i)).unit.app F)) := by
  have : Projective (Mod.regular (condensedRingObj Λ (Spec (.of (strictResidueRing k))))) :=
    projective_regular_of_isField Λ (isField_strictResidueRing (k := k))
      (isSepClosed_strictResidueRing (k := k))
  exact isIso_rightDerivedCoefficientSections_map_derivedUnit Λ _
    (isIso_coefficientSections_traitStrictClosedPoint_unit Λ) F

set_option maxHeartbeats 400000 in
/-- The same unit after derived direct image to `Spec ℤ` and derived coefficient sections. -/
theorem isIso_specZCoefficientSections_traitStrictClosedPoint_unit [Finite k]
    (F : DΛ[Λ, (traitNearbyModel ι₀ f₀).total]) :
    IsIso ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
      (R((toSpecZ (traitNearbyModel ι₀ f₀).total)_*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ
          (traitStrictClosedPoint (k := k) ≫ (traitNearbyModel ι₀ f₀).i)).unit.app F))) :=
  (isIso_iff_of_comm_sq
    ((rightDerivedLowerStarCompCoefficientSectionsIso Λ
      (toSpecZ (traitNearbyModel ι₀ f₀).total)).hom.naturality
      ((derivedUpperStarLowerStarAdjunction Λ
        (traitStrictClosedPoint (k := k) ≫ (traitNearbyModel ι₀ f₀).i)).unit.app F))
    (NatIso.hom_app_isIso _ _) (NatIso.hom_app_isIso _ _)).2
    (isIso_rightDerivedCoefficientSections_traitStrictClosedPoint_unit Λ F)

set_option maxHeartbeats 400000 in
/-- Over a finite field, derived coefficient sections invert the restriction from the geometric
generic fibre to the nearby stalk at the rational closed point. -/
theorem isIso_coefficientSections_traitNearbySectionsRestriction [Finite k] (B : DΛ[Λ, T₀]) :
    IsIso ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
      (traitNearbySectionsRestriction Λ B)) := by
  dsimp only [traitNearbySectionsRestriction]
  refine isIso_map_eqToHom_comp_comp _ _ _ _ _ _ _ ?_ ?_ ?_
    (isIso_specZCoefficientSections_traitStrictClosedPoint_unit Λ _)
  · exact NatIso.inv_app_isIso _ _
  · exact NatIso.hom_app_isIso _ _
  · exact (Functor.mapIso _ ((leftDerivedUpperStarComp Λ _ _).app _)).isIso_hom

/-- **The geometric generic fibre comparison is invertible** over a finite field, for every
complex on the punctured trait. -/
theorem isIso_traitGenericFibreComparison [Finite k] (D : DΛ[Λ, η₀]) :
    IsIso (traitGenericFibreComparison Λ D) := by
  have h₁ : IsIso (R((toSpecZ (traitNearbyGeneric ι₀ f₀))_*⟦Λ⟧).map (traitGenericFibreUnit Λ D)) := by
    have := isIso_traitGenericFibreUnit Λ D
    exact Functor.map_isIso _ _
  have h₂ := isIso_coefficientSections_traitNearbySectionsRestriction Λ (D((j₀)_!open⟦Λ⟧).obj D)
  unfold traitGenericFibreComparison
  exact isIso_map_comp_of_isIso_left _ _ _ h₁ h₂

end Trait

end Langlands.Henniart.Laumon

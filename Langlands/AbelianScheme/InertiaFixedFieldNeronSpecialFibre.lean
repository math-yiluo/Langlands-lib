import Langlands.AbelianScheme.InertiaFixedFieldNeronModel

/-! # The geometric special fibre over the inertia fixed field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel Langlands.GroupScheme
open Langlands.LocalGalois.SepClosed

set_option autoImplicit false

namespace Langlands.AbelianScheme.NeronModel

open GeometricSemiabelianDescent

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "V" => 𝒪[K]

local instance inertiaSpecialFibreDVR : IsDiscreteValuationRing W :=
  (inertiaFixedFieldStrictTrait K Ω).1

/-- Compare the two algebraic closures using the local map of valuation rings. -/
def inertiaFixedFieldResidueClosureEquiv :
    AlgebraicClosure (ResidueField W) ≃ₐ[ResidueField V]
      AlgebraicClosure (ResidueField V) :=
  letI : IsAlgClosure (ResidueField V) (ResidueField W) :=
    (inertiaFixedFieldStrictTrait K Ω).2.2.1
  IsAlgClosure.equivOfAlgebraic (ResidueField V) (ResidueField W) _ _

/-- The resulting map of geometric closed points. -/
def inertiaFixedFieldResidueSpecIso :
    Spec (.of (AlgebraicClosure (ResidueField W))) ≅
      Spec (.of (AlgebraicClosure (ResidueField V))) :=
  Scheme.Spec.mapIso (inertiaFixedFieldResidueClosureEquiv K Ω).symm.toRingEquiv.toCommRingCatIso.op

theorem inertiaFixedFieldSpecialSquare :
    geometricSpecialPoint W ≫ Spec.algebraMap V W =
      (inertiaFixedFieldResidueSpecIso K Ω).hom ≫ geometricSpecialPoint V := by
  change geometricSpecialPoint W ≫ Spec.algebraMap V W =
    Spec.map (CommRingCat.ofHom ((inertiaFixedFieldResidueClosureEquiv K Ω).symm :
      AlgebraicClosure (ResidueField V) →+* AlgebraicClosure (ResidueField W))) ≫
        geometricSpecialPoint V
  simp only [geometricSpecialPoint, Spec.algebraMap, Category.assoc, ← Spec.map_comp]
  congr 1
  ext v
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
    Function.comp_apply, RingHom.coe_coe]
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply (ResidueField V) (ResidueField W)
    (AlgebraicClosure (ResidueField W)), IsLocalRing.ResidueField.algebraMap_eq,
    IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_residue]

local notation "φ" => Iso.hom (inertiaFixedFieldResidueSpecIso K Ω)

variable {A : AbelianScheme (Spec (.of K))}

/-- Identify the geometric special fibre over the inertia fixed field with the pullback of
the original geometric special fibre. -/
def inertiaFixedFieldGeometricSpecialFibreIso (N : NeronModel V K A) :
    (inertiaFixedFieldBaseChange K Ω N).geometricSpecialFibre ≅
      (CommGroupScheme.baseChange φ).obj N.geometricSpecialFibre :=
  (commBaseChangeCompIso (Spec.algebraMap V W) (geometricSpecialPoint W) N.group).symm ≪≫
    commBaseChangeEqIso (inertiaFixedFieldSpecialSquare K Ω) N.group ≪≫
    commBaseChangeCompIso (geometricSpecialPoint V) φ N.group

/-- Pull back the inclusion of the geometric special identity component. -/
def inertiaFixedFieldIdentityComponentInclusion (N : NeronModel V K A)
    {J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField V))))}
    (i : J ⟶ N.geometricSpecialFibre) :
    (CommGroupScheme.baseChange φ).obj J ⟶
      (inertiaFixedFieldBaseChange K Ω N).geometricSpecialFibre :=
  (CommGroupScheme.baseChange φ).map i ≫
    (inertiaFixedFieldGeometricSpecialFibreIso K Ω N).inv

theorem inertiaFixedFieldIdentityComponent (N : NeronModel V K A)
    {J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField V))))}
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) :
    IsRelativeIdentityComponent (inertiaFixedFieldBaseChange K Ω N).geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom (inertiaFixedFieldIdentityComponentInclusion K Ω N i)) := by
  have : Smooth N.group.X.hom := N.property.smooth
  have hsmooth : Smooth N.geometricSpecialFibre.X.hom := by
    change Smooth (Limits.pullback.snd N.group.X.hom (geometricSpecialPoint V))
    infer_instance
  obtain ⟨H, j, hj, -, hconn⟩ :=
    RelativeIdentityComponent.smoothExistence _ N.geometricSpecialFibre.toGrp hsmooth
  let : GeometricallyConnected H.X.hom := hconn
  let : GeometricallyConnected J.X.hom := hi.geometricallyConnected hj
  exact (hi.baseChange φ).comp_iso
    (groupIso (inertiaFixedFieldGeometricSpecialFibreIso K Ω N).symm)

/-- A split presentation of the geometric special identity component pulls back to a
split presentation for the model over the inertia fixed field. -/
theorem hasGeometricSemiabelianReduction_inertiaFixedFieldBaseChange (N : NeronModel V K A)
    (hN : N.HasGeometricSemiabelianReduction) :
    (inertiaFixedFieldBaseChange K Ω N).HasGeometricSemiabelianReduction := by
  obtain ⟨J, i, hi, ⟨P⟩⟩ := hN
  exact ⟨_, inertiaFixedFieldIdentityComponentInclusion K Ω N i,
    inertiaFixedFieldIdentityComponent K Ω N i hi,
    ⟨P.baseChange φ⟩⟩

end Langlands.AbelianScheme.NeronModel

import Langlands.Stabilization.Geometric.LocalSourceSlices
import Langlands.Endoscopy.GeometricTransfer.CentralSupport
import Langlands.GroupScheme.Absolute.BorelMaximalTorusReduction
import Langlands.GroupScheme.SolvablePoints

/-! # Unipotent bases at all rational points of the centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

namespace SourceHeight

theorem central_semisimple (h : X.α = Iso.refl X.G) (z : centralPoints X.G) :
    TwistedSemisimple X.α z.val := by
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  obtain ⟨B, i, T, j, hb⟩ := exists_isBorelPair (b.obj X.G)
  have ha : (adjointAt X.α z.val).hom = 𝟙 X.G := by
    rw [adjointAt, h, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
    exact innerIso_hom_eq_id_of_mem_center _ z.property
  refine ⟨B, T, i, j, hb, Iso.refl _, Iso.refl _, ?_, ?_⟩
  · change i ≫ b.map (adjointAt X.α z.val).hom = 𝟙 _ ≫ i
    rw [ha, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  · change j ≫ b.map (adjointAt X.α z.val).hom = 𝟙 _ ≫ j
    rw [ha, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

theorem central_conjugate (h : X.α = Iso.refl X.G) (z : centralPoints X.G)
    (x : rationalPoints X.G) (hx : geometricConjugate X.α z.val x) : z.val = x := by
  let b := toAlgebraicClosure F
  let e := baseChangeBasePointsEquiv b X.G
  let Z := baseChangeBasePoint b X.G z.val
  have hc (y : rationalPoints ((GroupScheme.baseChange b).obj X.G)) : y * Z = Z * y := by
    have hz : X.G.constantPoint z.val (Over.mk b) ∈ (center X.G).carrier (Over.mk b) :=
      (center X.G).comp_mem _ z.property
    apply e.injective
    rw [map_mul, map_mul]
    change e y * e (e.symm _) = e (e.symm _) * e y
    rw [e.apply_symm_apply]
    exact (GroupScheme.commute_of_mem_center hz (e y)).eq.symm
  obtain ⟨y, hy⟩ := hx
  change y⁻¹ * Z * rationalPoints.map ((GroupScheme.baseChange b).map X.α.hom) y =
    baseChangeBasePoint b X.G x at hy
  rw [h, Iso.refl_hom, CategoryTheory.Functor.map_id, rationalPoints.map_apply, Grp.id_hom_hom,
    Category.comp_id, hc, mul_assoc, inv_mul_cancel, mul_one] at hy
  have hb := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Flat b := hb.2.1
  have : Surjective b := hb.1
  have : Epi b := Flat.epi_of_flat_of_surjective b
  apply Over.OverMorphism.ext
  apply (cancel_epi b).mp
  exact congrArg (fun f => f.left) (e.symm.injective hy)

variable (H : SourceHeight X)

/-- The occupied parameter of a rational central point. -/
def centralParameter (z : centralPoints X.G) : H.Occupied :=
  ⟨_, H.occupied z.val⟩

theorem central_fibre (h : X.α = Iso.refl X.G) (z : centralPoints X.G) :
    H.param.fibre (H.centralParameter z).val = {z.val} := by
  have hs := central_semisimple (X := X) h z
  ext x
  exact ⟨fun hx => (central_conjugate (X := X) h z x
    ((H.param.classes _ _ hs hx.1).mp hx.2.symm)).symm, by
    rintro (rfl : x = z.val)
    exact ⟨hs, rfl⟩⟩

end SourceHeight

namespace TranslatedUnipotent

open CentralTranslation

variable (meas : ∀ z : centralPoints X.G, Measures X z)

theorem pull_mul (z w : centralPoints X.G) (x : X.tests.Q) :
    invariantMap (meas w) (invariantMap (meas z) x) = invariantMap (meas (z * w)) x := by
  apply (orbitalQuotient X.tests).2
  intro p
  erw [invariant_eval, invariant_eval, invariant_eval]
  exact congrArg (fun i => X.tests.eval i x) (Subtype.ext (mul_assoc z.val w.val p.val).symm)

theorem pull_one (x : X.tests.Q) : invariantMap (meas 1) x = x := by
  apply (orbitalQuotient X.tests).2
  intro p
  exact (invariant_eval (meas 1) p x).trans
    (congrArg (fun i => X.tests.eval i x) (Subtype.ext (one_mul p.val)))

/-- Translate the whole unipotent distribution space by a central point. -/
def push (z : centralPoints X.G) : sourceOver X {1} ≃ₗ[ℂ] sourceOver X {z.val} where
  toFun d := ⟨(invariantMap (meas z)).dualMap d.val, by
    have h := source_mem (meas z) d.property
    simpa only [move, image_singleton, mul_one] using h⟩
  invFun d := ⟨(invariantMap (meas z⁻¹)).dualMap d.val, by
    have h := source_mem (meas z⁻¹) d.property
    simpa only [move, image_singleton, Subgroup.coe_inv, inv_mul_cancel] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv d := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change d.val (invariantMap (meas z) (invariantMap (meas z⁻¹) x)) = d.val x
    rw [pull_mul, inv_mul_cancel, pull_one]
  right_inv d := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change d.val (invariantMap (meas z⁻¹) (invariantMap (meas z) x)) = d.val x
    rw [pull_mul, mul_inv_cancel, pull_one]

variable (H : SourceHeight X) (h : X.α = Iso.refl X.G)
  {J : Type} (b : Module.Basis J ℂ (sourceOver X {1})) (par : Set J)

def atCentre (z : centralPoints X.G) :
    sourceOver X {1} ≃ₗ[ℂ] (H.centre (H.centralParameter z)).distributions :=
  (push meas z).trans (LinearEquiv.ofEq _ _ (congrArg (sourceOver X) (H.central_fibre h z).symm))

/-- All rational central translates of a single basis, with the same
parabolic labels at every translate. -/
def ofBasis : TranslatedUnipotent X (centralPoints X.G) J where
  lift z := ⟨z.val, Subgroup.mem_center_iff.mpr fun x =>
    (SimultaneousTransfer.commute_of_mem_center z.property x).eq.symm⟩
  centre z := H.centre (H.centralParameter z)
  fibre := H.central_fibre h
  basis z := b.map (atCentre meas H h z)
  par := par

theorem ofBasis_apply (z : centralPoints X.G) (j : J) (x : X.tests.Q) :
    ((ofBasis meas H h b par).basis z j).val x = (b j).val (invariantMap (meas z) x) := by
  change (b.map (atCentre meas H h z) j).val x = _
  rw [Module.Basis.map_apply]
  rfl

end TranslatedUnipotent
end Langlands.Stabilization.Geometric

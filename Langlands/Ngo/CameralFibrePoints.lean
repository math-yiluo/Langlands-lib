import Langlands.GroupScheme.StabilizerTransportProof

/-! # Points of the stabilizer along a section -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Ngo.Cameral.Fibre

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T V : Over S}
  (b : SchemeAction G Z) (ε : C ⟶ Z) (c : T ⟶ C)

/-- Forget the stabilizer condition and the parameter. -/
def point : (Over.mk c.left ⟶ (fibreGroup b ε).X) →* (T ⟶ G.X) where
  toFun a :=
    (Over.isoMk (Iso.refl _) c.w : T ≅ (Over.map C.hom).obj (Over.mk c.left)).hom ≫
      baseChangePointsEquiv C.hom G _ (a ≫ (fibreInclusion b ε).hom.hom)
  map_one' := by rw [MonObj.one_comp, map_one, MonObj.comp_one]
  map_mul' _ _ := by rw [MonObj.mul_comp, map_mul, MonObj.comp_mul]

theorem point_left (a : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    (point b ε c a).left = (a ≫ (fibreInclusion b ε).hom.hom).left ≫
      pullback.fst G.X.hom C.hom := Category.id_comp _

theorem point_injective [IsSeparated Z.hom] : Function.Injective (point b ε c) := by
  have : Mono (fibreInclusion b ε).hom.hom := (isClosedSubgroup_fibreInclusion b ε).mono_overHom
  intro a a' h
  apply (cancel_mono (fibreInclusion b ε).hom.hom).mp
  apply (baseChangePointsEquiv C.hom G (Over.mk c.left)).injective
  exact (cancel_epi (Over.isoMk (Iso.refl _) c.w : T ≅
    (Over.map C.hom).obj (Over.mk c.left)).hom).mp h

theorem raw_injective [IsSeparated Z.hom] (U : Over C.left) :
    Function.Injective (fun a : U ⟶ (fibreGroup b ε).X =>
      (a ≫ (fibreInclusion b ε).hom.hom).left ≫ pullback.fst G.X.hom C.hom) := by
  have : Mono (fibreInclusion b ε).hom.hom := (isClosedSubgroup_fibreInclusion b ε).mono_overHom
  intro a a' h
  apply (cancel_mono (fibreInclusion b ε).hom.hom).mp
  apply (baseChangePointsEquiv C.hom G U).injective
  exact Over.OverMorphism.ext h

theorem exists_iff (g : T ⟶ G.X) :
    (∃ a, point b ε c a = g) ↔ b.act g (c ≫ ε) = c ≫ ε := by
  let U := Over.mk c.left
  let i : T ≅ (Over.map C.hom).obj U := Over.isoMk (Iso.refl _) c.w
  let E := baseChangePointsEquiv C.hom G U
  have h : i.hom ≫ basePoint U = c := Over.OverMorphism.ext (Category.id_comp _)
  have hc : i.inv ≫ c = basePoint U := by rw [← h, Iso.inv_hom_id_assoc]
  have equiv : (∃ a, point b ε c a = g) ↔
      E.symm (i.inv ≫ g) ∈ (SubgroupFunctor.range (fibreInclusion b ε)).carrier U := by
    rw [SubgroupFunctor.mem_range]
    apply exists_congr
    intro a
    rw [← E.apply_eq_iff_eq, MulEquiv.apply_symm_apply, ← cancel_epi i.hom,
      Iso.hom_inv_id_assoc]
    rfl
  rw [equiv, mem_range_fibreInclusion_iff, show E (E.symm (i.inv ≫ g)) = _ from E.apply_symm_apply _,
    ← hc, Category.assoc, ← b.naturality, cancel_epi]

theorem fixed (a : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    b.act (point b ε c a) (c ≫ ε) = c ≫ ε := (exists_iff b ε c _).mp ⟨a, rfl⟩

theorem point_natural (a : Over.mk c.left ⟶ (fibreGroup b ε).X) {c' : V ⟶ C}
    (i : V ⟶ T) (l : Over.mk c'.left ⟶ Over.mk c.left) (hl : l.left = i.left) :
    point b ε c' (l ≫ a) = i ≫ point b ε c a := by
  apply Over.OverMorphism.ext
  rw [point_left, Over.comp_left, Over.comp_left, Over.comp_left, point_left,
    Over.comp_left, hl, Category.assoc, Category.assoc, Category.assoc]

theorem change [IsSeparated Z.hom] (α : G ⟶ G) (v : Z ⟶ Z)
    (hv : ∀ (g : T ⟶ G.X) (x : T ⟶ Z), b.act (g ≫ α.hom.hom) (x ≫ v) = b.act g x ≫ v)
    (c' : T ⟶ C) (hc' : c' ≫ ε = (c ≫ ε) ≫ v) :
    ∃ m : (Over.mk c.left ⟶ (fibreGroup b ε).X) →* (Over.mk c'.left ⟶ (fibreGroup b ε).X),
      ∀ a, (m a ≫ (fibreInclusion b ε).hom.hom).left ≫ pullback.fst G.X.hom C.hom =
        ((a ≫ (fibreInclusion b ε).hom.hom).left ≫ pullback.fst G.X.hom C.hom) ≫ α.hom.hom.left := by
  have lift (a : Over.mk c.left ⟶ (fibreGroup b ε).X) :
      ∃ a', point b ε c' a' = point b ε c a ≫ α.hom.hom := by
    apply (exists_iff b ε c' _).mpr
    rw [hc', hv, fixed]
  choose m hm using lift
  have hi := point_injective b ε c'
  refine ⟨{ toFun := m
            map_one' := hi (by rw [hm, map_one, map_one, MonObj.one_comp])
            map_mul' := fun a a' => hi (by rw [hm, map_mul, map_mul, hm, hm, MonObj.mul_comp]) }, ?_⟩
  intro a
  have ha := congrArg Over.Hom.left (hm a)
  rw [Over.comp_left, point_left, point_left] at ha
  exact ha

end Langlands.Ngo.Cameral.Fibre

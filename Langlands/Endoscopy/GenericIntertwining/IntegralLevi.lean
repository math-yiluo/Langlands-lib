import Langlands.Endoscopy.GenericIntertwining.IntegralEntries
import Langlands.GroupScheme.IntegralModel.DynamicCentralizer
import Langlands.GroupScheme.IntegralModel.SchematicClosure
import Langlands.GroupScheme.Dynamic.ClosedSubgroup

/-! # Homogeneous entry coordinates inside an integral Levi subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.IntegralChart

open IntegralModel

universe u v

/-- Restrict a continuous group isomorphism to corresponding subgroups. -/
def restrict {A : Type u} {B : Type v} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) (P : Subgroup A) (Q : Subgroup B)
    (h : ∀ a, a ∈ P ↔ e a ∈ Q) : P ≃ₜ* Q where
  toFun x := ⟨e x, (h x).mp x.property⟩
  invFun y := ⟨e.symm y, (h _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G D : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (M : IntegralModel ↥𝒪[F] F G)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- The integral chart of a dynamic unipotent group in a closed subgroup is a
chart for the intersection with the ambient radical, at the ambient level. -/
theorem nonempty_closed (P : SubgroupFunctor G) {p : D ⟶ G}
    (hp : P.IsRepresentedBy p) (hc : IsClosedSubgroup p)
    (L : IntegralModel ↥𝒪[F] F D) [Smooth L.group.X.hom] (j : L.Hom M p)
    (hj : IsClosedSubgroup j.hom) (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ L.group) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    Nonempty (IntegralChart F
      ((subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter (χ ≫ j.hom)))).subgroupOf
        (subgroupFunctorPoints P)) {x | (x.val : rationalPoints G) ∈ M.integralPoints}) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : IsClosedImmersion p.hom.hom.left := hc
  have : IsAffine D.X.left := isAffine_of_isAffineHom p.hom.hom.left
  let : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
  let e := rationalPointSubgroupHomeomorph F P p hp hc
  have he : M.genericCocharacter (χ ≫ j.hom) = L.genericCocharacter χ ≫ p := by
    simp only [genericCocharacter, Dynamic.baseChangeCocharacter, Functor.map_comp,
      Category.assoc, j.generic_comm]
  let U := subgroupFunctorPoints (Dynamic.unipotent (L.genericCocharacter χ))
  let V := (subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter (χ ≫ j.hom)))).subgroupOf
    (subgroupFunctorPoints P)
  have h : ∀ x, x ∈ U ↔ e x ∈ V := by
    intro x
    dsimp only [U, V]
    rw [he, Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ p hc]
    rfl
  obtain ⟨q⟩ := nonempty_of_model L χ
  refine ⟨q.transport (restrict e U V h) ?_⟩
  intro x
  rw [j.integralPoints_eq_comap hj]
  rfl

/-- Two cocharacters commuting over the integers give a chart on the inner
radical cut out by the generic centralizer of the first cocharacter. -/
theorem nonempty_centralizer [Smooth M.group.X.hom]
    (ν χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    (h : SubgroupFunctor.range χ ≤ Dynamic.centralizer ν) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    Nonempty (IntegralChart F
      ((subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))).subgroupOf
        (subgroupFunctorPoints (Dynamic.centralizer (M.genericCocharacter ν))))
      {x | (x.val : rationalPoints G) ∈ M.integralPoints}) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let p := Dynamic.Affine.centralizerHom (M.genericCocharacter ν)
  have hc := Dynamic.Affine.isClosedSubgroup_centralizerHom (M.genericCocharacter ν)
  have hr := M.range_centralizerHom_genericCocharacter ν
  let L := DynamicCentralizer.model M ν p hc hr
  let j := DynamicCentralizer.inclusion M ν p hc hr
  have : Smooth L.group.X.hom := Dynamic.smooth_affineCentralizer_overRing ν
    (inferInstance : Smooth M.group.X.hom)
  have hp := Dynamic.Affine.isRepresentedBy_centralizerHom ν
  let χ' : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ L.group := hp.factorHom χ h
  have he : χ' ≫ j.hom = χ := hp.factorHom_comp χ h
  have result := nonempty_closed M _ (Dynamic.Affine.isRepresentedBy_centralizerHom _) hc L j
    (DynamicCentralizer.isClosedSubgroup_inclusion M ν p hc hr) χ'
  rw [he] at result
  exact result

end Langlands.Endoscopy.GenericIntertwining.IntegralChart

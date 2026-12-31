import Langlands.Stabilization.Geometric.Descent.ParameterTorusDescent
import Langlands.Stabilization.Geometric.Descent.StableLocalization
import Langlands.GroupScheme.IdentityComponentRationalTransport

/-! # Components of a rational representative of a geometric torus point -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Galois
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison

section Comparison

variable {k : Type} [Field k] {A B C D : GroupScheme (Spec (CommRingCat.of k))}
  [Smooth C.X.hom] [IsAffineHom C.X.hom] [Smooth D.X.hom] [IsAffineHom D.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ A} {j : T.toGrp ⟶ B}
  {c : C ⟶ A} {d : D ⟶ B} {a : T ≅ T} {q : RationalComponentQuotient C}

/-- Carry both maps to the ambient group through a commuting square. -/
theorem ComponentAction.map_iso (e : C ≅ D) (f : A ≅ B) (hc : e.hom ≫ d = c ≫ f.hom)
    (hi : i ≫ f.hom = j) (h : ComponentAction c i q a) :
    ComponentAction d j (rationalComponentEquiv e q) a := by
  obtain ⟨x, rfl, hx⟩ := h
  refine ⟨x ≫ e.hom.hom.hom, rfl, ?_⟩
  have he : i ≫ f.hom = CommGroupScheme.groupHom (Iso.refl T).hom ≫ j :=
    hi.trans (Category.id_comp j).symm
  have hm := hx.transport (Iso.refl T) f he
  rw [show (Iso.refl T).symm = Iso.refl T from rfl, Iso.refl_trans, Iso.trans_refl] at hm
  apply hm.of_point_eq
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
    ← Grp.comp_hom_hom, hc, Grp.comp_hom_hom, Category.assoc]

theorem ComponentAction.map_iff (e : C ≅ D) (f : A ≅ B) (hc : e.hom ≫ d = c ≫ f.hom)
    (hi : i ≫ f.hom = j) :
    ComponentAction d j (rationalComponentEquiv e q) a ↔ ComponentAction c i q a := by
  refine ⟨fun h => ?_, fun h => h.map_iso e f hc hi⟩
  have hc' : e.inv ≫ c = d ≫ f.inv := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hi' : j ≫ f.inv = i := by rw [← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hh := h.map_iso e.symm f.symm hc' hi'
  rw [← rationalComponentEquiv_symm, MulEquiv.symm_apply_apply] at hh
  exact hh

end Comparison

variable {F : Type} [Field F] [CharZero F]
  {Q : GroupScheme (Spec (CommRingCat.of F))} {hQ : IsConnectedReductive Q}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
variable {Ω : Type} [Field Ω] [Algebra F Ω] [CharZero Ω]
local notation "TK" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F Ω)) T
variable {H : GroupScheme (Spec (CommRingCat.of Ω))}
variable {i : ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T).toGrp ⟶ H}
  {z : rationalPoints H} {y : rationalPoints Q}

/-- A rational point mapping to the given geometric point, with the geometric
 torus descending up to conjugation in the neutral centralizer. -/
structure RationalRepresentative (i : (TK).toGrp ⟶ H) (z : rationalPoints H)
    (hQ : IsConnectedReductive Q) (y : rationalPoints Q) where
  iso : baseChanged F Ω Q ≅ H
  point : rationalPoints.map iso.hom (rationalExtend F Ω Q y) = z
  compatible : DescendsModuloNeutral (K := Ω) (T := T) (fullCentralizer hQ y).hom (i ≫ iso.inv)

namespace RationalRepresentative

variable (hH : IsConnectedReductive H)

variable (r : RationalRepresentative (F := F) (Ω := Ω) (T := T) (H := H) (Q := Q) i z hQ y)
local notation "C" => fullCentralizer hQ y

local notation "GC" => GroupScheme.baseChange (baseMap F Ω)

/-- Scalar extension of a rational torus map needs no conjugation correction. -/
def of_rational (hQ : IsConnectedReductive Q) (y : rationalPoints Q) (j : T.toGrp ⟶ Q) :
    RationalRepresentative (T := T) (Ω := Ω) ((GC).map j) (rationalExtend F Ω Q y) hQ y where
  iso := Iso.refl _
  point := by rw [rationalPoints.map_apply, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]
  compatible := by
    rw [Iso.refl_inv, Category.comp_id]
    exact DescendsModuloNeutral.of_rational (K := Ω) (fullCentralizer hQ y).hom j

/-- The comparison on full centralizers induced by the ambient isomorphism. -/
def fullIso : baseChanged F Ω (C).group ≅ (fullCentralizer hH z).group :=
  centralizerIso hQ hH y r.iso ≪≫ eqToIso (congrArg (fun w => (fullCentralizer hH w).group) r.point)

omit [CharZero Ω] in
theorem fullIso_fac : (r.fullIso hH).hom ≫ (fullCentralizer hH z).hom = (GC).map (C).hom ≫ r.iso.hom := by
  obtain ⟨e, rfl, he⟩ := r
  simpa only [fullIso, eqToIso_refl, Iso.trans_refl] using centralizerIso_fac hQ hH y e

/-- Transport of geometric components from the rational model. -/
def components : RationalComponentQuotient (baseChanged F Ω (C).group) ≃*
    RationalComponentQuotient (fullCentralizer hH z).group := rationalComponentEquiv (r.fullIso hH)

theorem action_iff (q : RationalComponentQuotient (baseChanged F Ω (C).group)) (a : TK ≅ TK) :
    ComponentAction (fullCentralizer hH z).hom i (r.components hH q) a ↔
      ComponentAction ((GC).map (C).hom) (i ≫ r.iso.inv) q a :=
  ComponentAction.map_iff (i := i ≫ r.iso.inv) (j := i) (r.fullIso hH) r.iso (r.fullIso_fac hH)
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Conjugate a component using the rational structure while transporting
 its torus automorphism by the fixed rational structure on the torus. -/
theorem conjugate (σ : Ω ≃ₐ[F] Ω) {q : RationalComponentQuotient (baseChanged F Ω (C).group)}
    {a : TK ≅ TK} (hp : ComponentAction (fullCentralizer hH z).hom i (r.components hH q) a) :
    ComponentAction (fullCentralizer hH z).hom i (r.components hH (rationalComponentConjugate F Ω (C).group σ q))
      (torusAutGaloisTransport F Ω (T := T) σ a) :=
  (r.action_iff hH _ _).mpr (r.compatible.transport σ ((r.action_iff hH _ _).mp hp))

end RationalRepresentative
end Langlands.Stabilization.Geometric.Descent.Parameter

import Langlands.Stabilization.Geometric.MultipleHom
import Langlands.GroupScheme.Descent.LocalGaloisInvariant
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.CentralIsogeny.FpqcReflectionHelpers
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Transporting the central torus across a frame -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.GroupScheme.LocalGroupIso

variable {B S : Scheme.{u}} {b : S ⟶ B} {Z M N : GroupScheme B}
    (e : LocalGroupIso M N (Over.mk b)) (j : Z ⟶ M)

/-- Descent compatibility when invariance is only known on the image of `j`. -/
theorem compatible_precomp (a : S ⟶ S) (ha : a ≫ b = b)
    (h : ∀ {T : Over B} (c : T ⟶ Over.mk b) (z : T ⟶ Z.X),
      e.toFun (c ≫ coverMap b a ha) (z ≫ j.hom.hom) = e.toFun c (z ≫ j.hom.hom)) :
    (Over.pullback a).mapGrp.map ((Over.pullback b).mapGrp.map j ≫ e.toBaseChangeIso.hom) ≫
      (descentBaseChangeIso b a ha N).hom = (descentBaseChangeIso b a ha Z).hom ≫
        (Over.pullback b).mapGrp.map j ≫ e.toBaseChangeIso.hom := by
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (descentBaseChangeIso b a ha Z).hom,
    ← descentBaseChangeIso_naturality, Category.assoc]
  apply hom_ext_points
  intro T x
  apply (baseChangePointsEquiv b N T).injective
  rw [comp_comp_hom, comp_comp_hom, comp_comp_hom, comp_comp_hom, compatible_left,
    compatible_right]
  have key (y : (Over.map b).obj ((Over.map a).obj T) ⟶ Z.X) :
      (descentTestIso b a ha T).hom ≫
        e.toFun (baseChangeTestPoint ((Over.map a).obj T)) (y ≫ j.hom.hom) =
      e.toFun (baseChangeTestPoint T) ((descentTestIso b a ha T).hom ≫ y ≫ j.hom.hom) := by
    refine (e.naturality (descentTestIso b a ha T).hom
      (baseChangeTestPoint (U := Over.mk b) ((Over.map a).obj T)) (y ≫ j.hom.hom)).symm.trans ?_
    rw [testPoint_descent, ← Category.assoc, h]
    rfl
  simp only [GroupScheme.baseChange, baseChangePointsEquiv_comp]
  exact key _

/-- Recover the transported embedding on all test schemes with a cover point. -/
theorem comp_eq_of_baseChange_precomp (f : Z ⟶ N)
    (hf : (Over.pullback b).mapGrp.map f = (Over.pullback b).mapGrp.map j ≫ e.toBaseChangeIso.hom)
    {T : Over B} (c : T ⟶ Over.mk b) (z : T ⟶ Z.X) :
    z ≫ f.hom.hom = e.toFun c (z ≫ j.hom.hom) := by
  let U : Over S := Over.mk c.left
  let i : (Over.map b).obj U ≅ T :=
    Over.isoMk (Iso.refl _) (by rw [Iso.refl_hom, Category.id_comp]; exact (Over.w c).symm)
  have hi : i.hom ≫ c = baseChangeTestPoint (U := Over.mk b) U :=
    Over.OverMorphism.ext (Category.id_comp _)
  apply (cancel_epi i.hom).mp
  have h1 := baseChangePointsEquiv_comp b f U ((baseChangePointsEquiv b Z U).symm (i.hom ≫ z))
  rw [MulEquiv.apply_symm_apply, hf, comp_comp_hom] at h1
  erw [e.toBaseChangeIso_hom_points] at h1
  simp only [Over.mk_hom] at h1
  rw [baseChangePointsEquiv_comp, MulEquiv.apply_symm_apply, ← hi, Category.assoc,
    e.naturality, Category.assoc] at h1
  exact h1.symm

end Langlands.GroupScheme.LocalGroupIso

namespace Langlands.Stabilization.Geometric

open GroupScheme

variable {F : Type u} [Field F] [CharZero F] {I : Type} {C : I → Component F}
    {Z : GroupScheme (Spec (CommRingCat.of F))} {l : I} {j : Z ⟶ (C l).G}

namespace Frame

/-- Inner changes of coordinates do not change the image of the center. -/
theorem conj_center (f : Frame C) (hj : IsCentral j) (i : I)
    {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (z : T ⟶ Z.X)
    (g : T ⟶ (C i).G.X) :
    MulAut.conj g ((f.ψ i l).toFun a (z ≫ j.hom.hom)) =
      (f.ψ i l).toFun a (z ≫ j.hom.hom) := by
  obtain ⟨y, rfl⟩ := ((f.ψ i l).toFun a).surjective g
  have hc := (commute_of_mem_center (hj T z) y).map ((f.ψ i l).toFun a)
  rw [MulAut.conj_apply, ← hc.eq, mul_inv_cancel_right]

set_option maxHeartbeats 500000 in
/-- An embedding of the center in one component has a rational transport to
any other component. -/
theorem exists_transport (f : Frame C) [IsAffineHom Z.X.hom] (hj : IsCentral j)
    (hc : IsClosedSubgroup j) (i : I) :
    ∃ t : Z ⟶ (C i).G, IsClosedSubgroup t ∧ IsCentral t ∧
      ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (z : T ⟶ Z.X),
        z ≫ t.hom.hom = (f.ψ i l).toFun a (z ≫ j.hom.hom) := by
  let b := algebraBaseMap F (AlgebraicClosure F)
  let e : LocalGroupIso (C l).G (C i).G (Over.mk b) := f.ψ i l
  let := (C i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (C i).G.X.hom
  let := isAffine_of_isAffineHom Z.X.hom
  let : Flat b := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
  let : Surjective b := (fieldExtension_fpqc F (AlgebraicClosure F)).1
  obtain ⟨t, ht⟩ := GroupScheme.Descent.GaloisHom.exists_hom (k := F) (L := AlgebraicClosure F)
    (G := Z) (H := (C i).G)
    ((GroupScheme.baseChange b).map j ≫ e.toBaseChangeIso.hom) (fun σ =>
      e.compatible_precomp j _ (galoisBaseMap_over F (AlgebraicClosure F) σ) (by
        intro T a z
        exact (f.conj_center hj i (a ≫ galArrow σ) z _).symm.trans
          (f.inner i l σ a (z ≫ j.hom.hom)).symm))
  refine ⟨t, IsClosedSubgroup.of_baseChange_of_isAffine b ?_, IsCentral.of_baseChange b ?_,
    fun a z => e.comp_eq_of_baseChange_precomp j t ht a z⟩
  · rw [ht]
    exact (hc.baseChange b).comp_iso e.toBaseChangeIso
  · rw [ht]
    exact (hj.baseChange b).comp_iso e.toBaseChangeIso

end Frame

omit [CharZero F] in
/-- Equality of homomorphisms can be tested on schemes equipped with a
geometric base point. -/
theorem hom_ext_bar {N : GroupScheme (Spec (CommRingCat.of F))} {u v : Z ⟶ N}
    (h : ∀ {T : Over (Spec (CommRingCat.of F))} (_ : T ⟶ barSpec F) (z : T ⟶ Z.X),
      z ≫ u.hom.hom = z ≫ v.hom.hom) : u = v := by
  let b := algebraBaseMap F (AlgebraicClosure F)
  let : Flat b := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
  let : Surjective b := (fieldExtension_fpqc F (AlgebraicClosure F)).1
  let : QuasiCompact b := (fieldExtension_fpqc F (AlgebraicClosure F)).2.2
  suffices he : (Over.pullback b).mapGrp.map u = (Over.pullback b).mapGrp.map v by
    apply Grp.hom_ext
    apply (Over.pullback b).map_injective
    exact congrArg (fun f => f.hom.hom) he
  apply hom_ext_points
  intro T x
  apply (baseChangePointsEquiv b N T).injective
  rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_comp]
  exact h (LocalGroupIso.baseChangeTestPoint (U := barSpec F) T) _

namespace CentralTorus

variable {A : MultipleGroup F} {W : CommGroupScheme (Spec (CommRingCat.of F))}
    (hw : IsInducedTorus W) (k : A.Index) (m : W.toGrp ⟶ (A.component k).G)
    (hc : IsClosedSubgroup m) (hz : IsCentral m)

private def transport (i : A.Index) : W.toGrp ⟶ (A.component i).G := by
  let := hw.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact (A.isClass.choose.exists_transport hz hc i).choose

private theorem transport_spec (i : A.Index) :
    IsClosedSubgroup (transport hw k m hc hz i) ∧ IsCentral (transport hw k m hc hz i) ∧
      ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (z : T ⟶ W.toGrp.X),
        z ≫ (transport hw k m hc hz i).hom.hom =
          (A.isClass.choose.ψ i k).toFun a (z ≫ m.hom.hom) := by
  let := hw.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact (A.isClass.choose.exists_transport hz hc i).choose_spec

/-- Give the original torus a compatible system of embeddings into every component. -/
def ofComponent : CentralTorus A where
  Z := W
  induced := hw
  embed := transport hw k m hc hz
  closed i := (transport_spec hw k m hc hz i).1
  central i := (transport_spec hw k m hc hz i).2.1
  compatible := by
    intro g hg i j T a z
    obtain ⟨x, hx, _⟩ := (A.isClass.choose_spec.2 g).mp hg
    rw [(transport_spec hw k m hc hz j).2.2 a z, (transport_spec hw k m hc hz i).2.2 a z,
      hx, ← A.isClass.choose.comp, A.isClass.choose.conj_center hz]

@[simp] theorem ofComponent_embed : (ofComponent hw k m hc hz).embed k = m := by
  change transport hw k m hc hz k = m
  apply hom_ext_bar
  intro T a z
  rw [(transport_spec hw k m hc hz k).2.2 a z]
  let f := A.isClass.choose
  exact ((f.ψ k k).toFun a).injective (f.comp k k k a (z ≫ m.hom.hom)).symm

end CentralTorus

end Langlands.Stabilization.Geometric

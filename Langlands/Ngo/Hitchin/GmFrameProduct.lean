import Langlands.Ngo.Hitchin.GmFrameTorsor
import Langlands.AlgebraicGeometry.Modules.TensorFrameRatio
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof
import Langlands.AlgebraicGeometry.Picard.LineBundleInverse

/-! # Products of frame torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.SchemeModule.RigidifiedModule
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.Hitchin.GmFrame

local notation "pb" => Scheme.Modules.pullback

section Trivialization

variable {Y X X' : Scheme.{u}}

/-- A frame of a pulled-back line, as a trivialization of the pulled-back module. -/
def toTriv (a : X ⟶ Y) {L : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L) :
    (pb a).obj L.of.obj ≅ structureSheaf X :=
  ((LineBundle.forget X).mapIso s.iso).symm ≪≫ pullbackUnitIso a

/-- A trivialization of a pulled-back module, as a frame of the pulled-back line. -/
def ofTriv (a : X ⟶ Y) {L : PicardGroupoid Y} (τ : (pb a).obj L.of.obj ≅ structureSheaf X) :
    (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L :=
  ⟨ObjectProperty.isoMk _ (pullbackUnitIso a ≪≫ τ.symm)⟩

lemma toTriv_inv (a : X ⟶ Y) {L : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L) :
    (toTriv a s).inv = (pullbackUnitIso a).inv ≫ s.iso.hom.hom :=
  rfl

lemma toTriv_ofTriv (a : X ⟶ Y) {L : PicardGroupoid Y}
    (τ : (pb a).obj L.of.obj ≅ structureSheaf X) : toTriv a (ofTriv a τ) = τ := by
  ext1
  change (τ.hom ≫ (pullbackUnitIso a).inv) ≫ (pullbackUnitIso a).hom = τ.hom
  simp

lemma ofTriv_toTriv (a : X ⟶ Y) {L : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L) : ofTriv a (toTriv a s) = s := by
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  change (pullbackUnitIso a).hom ≫ (pullbackUnitIso a).inv ≫ s.iso.hom.hom = s.iso.hom.hom
  simp

lemma toTriv_injective (a : X ⟶ Y) {L : PicardGroupoid Y} :
    Function.Injective (toTriv a (L := L)) := fun s t h => by
  rw [← ofTriv_toTriv a s, h, ofTriv_toTriv]

/-- The automorphism of the structure sheaf given by a unit acting on the trivial frame. -/
def scalarAut (a : X ⟶ Y) (r : Γ(X, ⊤)ˣ) : structureSheaf X ≅ structureSheaf X :=
  (pullbackUnitIso a).symm ≪≫
    ((LineBundle.forget X).mapIso (PicardGroupoid.unitHomEquiv
      ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r).iso).symm ≪≫
    pullbackUnitIso a

lemma toTriv_unit_comp (a : X ⟶ Y) {L : PicardGroupoid Y} (r : Γ(X, ⊤)ˣ)
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L) :
    toTriv a (PicardGroupoid.unitHomEquiv ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r ≫
      s) = toTriv a s ≪≫ scalarAut a r := by
  ext1
  change (s.iso.inv.hom ≫ (PicardGroupoid.unitHomEquiv
      ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r).iso.inv.hom) ≫
        (pullbackUnitIso a).hom =
    (s.iso.inv.hom ≫ (pullbackUnitIso a).hom) ≫ ((pullbackUnitIso a).inv ≫
      (PicardGroupoid.unitHomEquiv
        ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r).iso.inv.hom ≫
      (pullbackUnitIso a).hom)
  simp

/-- The pullback of a morphism of pulled-back lines, on underlying modules. -/
lemma pullHom_iso_hom_hom (f : X ⟶ Y) (g : X' ⟶ X) {L M : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback f).obj L ⟶ (PicardGroupoid.pullback f).obj M) :
    (pullHom (F := PicardGroupoid.pseudofunctor) s g (g ≫ f) (g ≫ f) rfl rfl).iso.hom.hom =
      (Scheme.Modules.pullbackComp g f).inv.app L.of.obj ≫ (pb g).map s.iso.hom.hom ≫
        (Scheme.Modules.pullbackComp g f).hom.app M.of.obj :=
  rfl

lemma evaluateFrame_inv (a : X' ⟶ X) {p : X ⟶ Y} {q : X' ⟶ Y} (h : a ≫ p = q) {M : Y.Modules}
    (t : (pb p).obj M ≅ structureModule X) :
    (evaluateFrame a h t).inv =
      (pullbackUnitIso a).inv ≫ (pb a).map t.inv ≫ (compIso a p q h M).hom :=
  rfl

/-- Restricting a frame evaluates the corresponding trivialization. -/
lemma toTriv_pullHom (f : X ⟶ Y) (g : X' ⟶ X) (p : X' ⟶ Y) (h : g ≫ f = p)
    {L : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback f).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback f).obj L) :
    toTriv p (pullHom (F := PicardGroupoid.pseudofunctor) s g p p h h) =
      evaluateFrame g h (toTriv f s) := by
  subst h
  have hu : (pullbackUnitIso (g ≫ f)).inv ≫
      (Scheme.Modules.pullbackComp g f).inv.app (SheafOfModules.unit Y.ringCatSheaf) =
      (pullbackUnitIso g).inv ≫ (pb g).map (pullbackUnitIso f).inv := by
    have h1 := compIso_unit g f (g ≫ f) rfl
    rw [Langlands.Scheme.Modules.compIso_hom, compHom_rfl] at h1
    exact (Iso.inv_eq_inv
      ((Scheme.Modules.pullbackComp g f).app _ ≪≫ pullbackUnitIso (g ≫ f))
      ((pb g).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso g)).mpr h1
  apply Iso.ext
  rw [← Iso.inv_eq_inv, toTriv_inv, evaluateFrame_inv, toTriv_inv, pullHom_iso_hom_hom,
    Functor.map_comp, Category.assoc, Langlands.Scheme.Modules.compIso_hom, compHom_rfl]
  exact (reassoc_of% hu) _

end Trivialization

section Tensor

variable {Y X X' : Scheme.{u}}

/-- The tensor product of two lines. -/
abbrev tensorLine (L M : PicardGroupoid Y) : PicardGroupoid Y :=
  Core.mk (LineBundle.tensor pullbackTensorComparisonIsIso L.of M.of)

/-- The tensor product of two frames. -/
def frameTensor (a : X ⟶ Y) {L M : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L)
    (t : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj M) :
    (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj (tensorLine L M) :=
  ofTriv a (tensorPullbackTrivialization pullbackTensorComparisonIsIso a (toTriv a s) (toTriv a t))

lemma toTriv_frameTensor (a : X ⟶ Y) {L M : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L)
    (t : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj M) :
    toTriv a (frameTensor a s t) =
      tensorPullbackTrivialization pullbackTensorComparisonIsIso a (toTriv a s) (toTriv a t) :=
  toTriv_ofTriv a _

lemma frameTensor_unit_comp_left (a : X ⟶ Y) {L M : PicardGroupoid Y} (r : Γ(X, ⊤)ˣ)
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L)
    (t : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj M) :
    frameTensor a (PicardGroupoid.unitHomEquiv
        ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r ≫ s) t =
      PicardGroupoid.unitHomEquiv ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r ≫
        frameTensor a s t := by
  apply toTriv_injective a
  rw [toTriv_frameTensor, toTriv_unit_comp, toTriv_unit_comp, toTriv_frameTensor]
  exact tensorPullbackTrivialization_trans_left pullbackTensorComparisonIsIso a _ _ _

lemma frameTensor_unit_comp_right (a : X ⟶ Y) {L M : PicardGroupoid Y} (r : Γ(X, ⊤)ˣ)
    (s : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj L)
    (t : (PicardGroupoid.pullback a).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback a).obj M) :
    frameTensor a s (PicardGroupoid.unitHomEquiv
        ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r ≫ t) =
      PicardGroupoid.unitHomEquiv ((LineBundle.pullback a).obj (LineBundle.trivial Y)) r ≫
        frameTensor a s t := by
  apply toTriv_injective a
  rw [toTriv_frameTensor, toTriv_unit_comp, toTriv_unit_comp, toTriv_frameTensor]
  exact tensorPullbackTrivialization_trans_right pullbackTensorComparisonIsIso a _ _ _

lemma frameTensor_pullHom (f : X ⟶ Y) (g : X' ⟶ X) (p : X' ⟶ Y) (h : g ≫ f = p)
    {L M : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback f).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback f).obj L)
    (t : (PicardGroupoid.pullback f).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback f).obj M) :
    pullHom (F := PicardGroupoid.pseudofunctor) (frameTensor f s t) g p p h h =
      frameTensor p (pullHom (F := PicardGroupoid.pseudofunctor) s g p p h h)
        (pullHom (F := PicardGroupoid.pseudofunctor) t g p p h h) := by
  apply toTriv_injective p
  simp only [toTriv_pullHom, toTriv_frameTensor]
  exact evaluateFrame_tensorPullbackTrivialization pullbackTensorComparisonIsIso g h _ _

lemma frameTensor_restrict {T U : Over Y} (i : U ⟶ T) {L M : PicardGroupoid Y}
    (s : (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback T.hom).obj L)
    (t : (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback T.hom).obj M) :
    (PicardGroupoid.pseudofunctor.presheafHom (Core.mk (LineBundle.trivial Y))
        (tensorLine L M)).map i.op (frameTensor T.hom s t) =
      frameTensor U.hom
        ((PicardGroupoid.pseudofunctor.presheafHom (Core.mk (LineBundle.trivial Y)) L).map i.op s)
        ((PicardGroupoid.pseudofunctor.presheafHom (Core.mk (LineBundle.trivial Y)) M).map i.op
          t) :=
  frameTensor_pullHom T.hom i.left U.hom (Over.w i) s t

end Tensor

section Torsor

variable {Y : Scheme.{u}} (L M : PicardGroupoid Y)

/-- The tensor product of frames, as a map of frame torsors. -/
def frameMul : (frameTorsor L).X ⊗ (frameTorsor M).X ⟶ (frameTorsor (tensorLine L M)).X :=
  (frameEquiv (tensorLine L M) ((frameTorsor L).X ⊗ (frameTorsor M).X)).symm
    (frameTensor ((frameTorsor L).X ⊗ (frameTorsor M).X).hom
      (frameEquiv L _ (fst (frameTorsor L).X (frameTorsor M).X))
      (frameEquiv M _ (snd (frameTorsor L).X (frameTorsor M).X)))

lemma frameMul_spec {W : Over Y} (p : W ⟶ (frameTorsor L).X) (r : W ⟶ (frameTorsor M).X) :
    frameEquiv (tensorLine L M) W (lift p r ≫ frameMul L M) =
      frameTensor W.hom (frameEquiv L W p) (frameEquiv M W r) := by
  rw [frameEquiv_comp, frameMul, Equiv.apply_symm_apply, frameTensor_restrict,
    ← frameEquiv_comp, ← frameEquiv_comp, lift_fst, lift_snd]

lemma frameMul_smul_left {W : Over Y} (g : W ⟶ (Gm Y).X) (p : W ⟶ (frameTorsor L).X)
    (r : W ⟶ (frameTorsor M).X) :
    lift (g • p) r ≫ frameMul L M = g • (lift p r ≫ frameMul L M) := by
  apply (frameEquiv (tensorLine L M) W).injective
  rw [frameEquiv_smul, frameMul_spec, frameMul_spec, frameEquiv_smul,
    frameTensor_unit_comp_left]

lemma frameMul_smul_right {W : Over Y} (g : W ⟶ (Gm Y).X) (p : W ⟶ (frameTorsor L).X)
    (r : W ⟶ (frameTorsor M).X) :
    lift p (g • r) ≫ frameMul L M = g • (lift p r ≫ frameMul L M) := by
  apply (frameEquiv (tensorLine L M) W).injective
  rw [frameEquiv_smul, frameMul_spec, frameMul_spec, frameEquiv_smul,
    frameTensor_unit_comp_right]

variable {L M} {P Q : GmTorsor Y}

/-- The balanced map from a product of torsors identified with frame torsors. -/
def productMap (eP : P ⟶ frameTorsor L) (eQ : Q ⟶ frameTorsor M) :
    P.X ⊗ Q.X ⟶ (frameTorsor (tensorLine L M)).X :=
  lift (fst P.X Q.X ≫ eP.iso.hom) (snd P.X Q.X ≫ eQ.iso.hom) ≫ frameMul L M

lemma productMap_lift (eP : P ⟶ frameTorsor L) (eQ : Q ⟶ frameTorsor M) {W : Over Y}
    (p : W ⟶ P.X) (r : W ⟶ Q.X) :
    lift p r ≫ productMap eP eQ = lift (p ≫ eP.iso.hom) (r ≫ eQ.iso.hom) ≫ frameMul L M := by
  rw [productMap, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

lemma productMap_smul_left (eP : P ⟶ frameTorsor L) (eQ : Q ⟶ frameTorsor M) {W : Over Y}
    (g : W ⟶ (Gm Y).X) (p : W ⟶ P.X) (r : W ⟶ Q.X) :
    lift (g • p) r ≫ productMap eP eQ = g • (lift p r ≫ productMap eP eQ) := by
  rw [productMap_lift, productMap_lift, eP.equivariant, frameMul_smul_left]

lemma productMap_smul_right (eP : P ⟶ frameTorsor L) (eQ : Q ⟶ frameTorsor M) {W : Over Y}
    (g : W ⟶ (Gm Y).X) (p : W ⟶ P.X) (r : W ⟶ Q.X) :
    lift p (g • r) ≫ productMap eP eQ = g • (lift p r ≫ productMap eP eQ) := by
  rw [productMap_lift, productMap_lift, eQ.equivariant, frameMul_smul_right]

/-- A contracted product of torsors identified with frame torsors maps to the frame torsor
of the tensor product. -/
theorem nonempty_productHom (D : FppfTorsor.ContractedProduct P Q) (eP : P ⟶ frameTorsor L)
    (eQ : Q ⟶ frameTorsor M) : Nonempty (D.Q ⟶ frameTorsor (tensorLine L M)) := by
  obtain ⟨b, hb, -⟩ := D.existsUnique_desc (productMap eP eQ)
    (fun h p r => (productMap_smul_left eP eQ h p r).trans
      (productMap_smul_right eP eQ h p r).symm)
  refine ⟨FppfTorsor.EquivariantMap.toHom (P := D.Q) (Q := frameTorsor (tensorLine L M))
    ⟨b, fun {W} g z => ?_⟩⟩
  apply D.local_lift_ext z
  intro U t p r hpr
  calc t ≫ (g • z) ≫ b = ((t ≫ g) • (lift p r ≫ D.q)) ≫ b := by
        rw [← Category.assoc, ModObj.comp_smul, ← hpr]
    _ = lift ((t ≫ g) • p) r ≫ D.q ≫ b := by
        rw [← D.smul_left, Category.assoc]
    _ = (t ≫ g) • (lift p r ≫ D.q ≫ b) := by
        rw [hb, productMap_smul_left]
    _ = t ≫ (g • (z ≫ b)) := by
        rw [ModObj.comp_smul, ← Category.assoc t z b, ← hpr, Category.assoc]

end Torsor

end Langlands.Ngo.Hitchin.GmFrame

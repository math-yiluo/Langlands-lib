import Langlands.GroupScheme.Loop.Lattices
import Langlands.GroupScheme.GLFrame.ComparisonProof
import Langlands.GroupScheme.Loop.LatticeComparison

/-! # Lattices and framed projective modules on the disc -/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace Langlands.GroupScheme.Loop
namespace Lattice

open GLFrame

variable {r : ℕ} {A : Type u} [CommRing A]

abbrev discRing (A : Type u) [CommRing A] := CommRingCat.of (PowerSeries A)

abbrev inverted (A : Type u) [CommRing A] : discRing A ⟶ CommRingCat.of (LaurentSeries A) :=
  CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A))

def projective (L : Lattice r A) : Projective (discRing A) r where
  M := ModuleCat.of (PowerSeries A) L.val
  finite := L.property.finite
  projective := L.property.projective
  rank := (latticeFrame L).1

def frame (L : Lattice r A) : Frame (projective L) (inverted A) :=
  (isBaseChange L).equiv.symm

variable {P Q : Projective (discRing A) r}

def inverseFrame (x : Frame P (inverted A)) :
    LaurentSeries A ⊗[PowerSeries A] P.M ≃ₗ[LaurentSeries A] Columns r A := x.symm

def imageMap (x : Frame P (inverted A)) : P.M →ₗ[PowerSeries A] Columns r A :=
  ((inverseFrame x).toLinearMap.restrictScalars (PowerSeries A)).comp
    (TensorProduct.mk (PowerSeries A) (LaurentSeries A) P.M 1)

lemma imageMap_injective (x : Frame P (inverted A)) : Function.Injective (imageMap x) := by
  have : FaithfulSMul (PowerSeries A) (LaurentSeries A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr HahnSeries.ofPowerSeries_injective
  have : Module.Projective (PowerSeries A) P.M := P.projective
  exact (inverseFrame x).injective.comp
    (Module.Flat.tensorProduct_mk_injective (PowerSeries A) P.M (LaurentSeries A))

lemma imageMap_baseChange (x : Frame P (inverted A)) :
    IsBaseChange (LaurentSeries A) (imageMap x) :=
  IsBaseChange.of_equiv x.symm (fun _ => rfl)

def imageLattice (x : Frame P (inverted A)) : Lattice r A := by
  have : Module.Finite (PowerSeries A) P.M := P.finite
  have : Module.Projective (PowerSeries A) P.M := P.projective
  let e := LinearEquiv.ofInjective (imageMap x) (imageMap_injective x)
  refine ⟨LinearMap.range (imageMap x), Module.Finite.equiv e,
    Module.Projective.of_equiv e, ?_⟩
  apply top_unique
  intro v _
  refine (imageMap_baseChange x).inductionOn v ?_ ?_ ?_
  · exact fun m => Submodule.subset_span ⟨m, rfl⟩
  · exact fun s w h => Submodule.smul_mem _ s h
  · exact fun a b ha hb => Submodule.add_mem _ ha hb

lemma imageMap_frame (L : Lattice r A) (a : L.val) :
    imageMap (frame L) a = a.val := by
  change (isBaseChange L).equiv (1 ⊗ₜ[PowerSeries A] a) = _
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

lemma imageLattice_frame (L : Lattice r A) : imageLattice (frame L) = L := by
  apply Subtype.ext
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    exact (imageMap_frame L a).symm ▸ (show (a : L.val).val ∈ L.val from (a : L.val).property)
  · exact fun hv => ⟨⟨v, hv⟩, imageMap_frame L _⟩

lemma imageMap_mapFrame (e : P ⟶ Q) (x : Frame P (inverted A)) (m : P.M) :
    imageMap (mapFrame e x) ((iso e).hom m) = imageMap x m := by
  let u := (iso ((GLFrame.extend (inverted A) r).map e)).toLinearEquiv
  change x.symm (u.symm ((1 : LaurentSeries A) ⊗ₜ[PowerSeries A] (iso e).hom m)) =
    x.symm ((1 : LaurentSeries A) ⊗ₜ[PowerSeries A] m)
  have h : u ((1 : LaurentSeries A) ⊗ₜ[PowerSeries A] m) =
      ((1 : LaurentSeries A) ⊗ₜ[PowerSeries A] (iso e).hom m) :=
    ModuleCat.ExtendScalars.map_tmul (inverted A).hom (iso e).hom 1 m
  exact congrArg x.symm (u.symm_apply_eq.mpr h.symm)

lemma frame_ext {x y : Frame P (inverted A)} (he : ∀ m, imageMap x m = imageMap y m) :
    x = y := by
  have h : (inverseFrame x).symm.toLinearMap = (inverseFrame y).symm.toLinearMap := by
    apply (imageMap_baseChange x).algHom_ext
    intro m
    change (inverseFrame x).symm ((inverseFrame x) _) = (inverseFrame y).symm (imageMap x m)
    rw [LinearEquiv.symm_apply_apply, he]
    exact ((inverseFrame y).symm_apply_apply _).symm
  exact LinearEquiv.toLinearMap_injective h

lemma mapFrame_iff (e : P ⟶ Q) (x : Frame P (inverted A)) (y : Frame Q (inverted A)) :
    mapFrame e x = y ↔ ∀ m : P.M, imageMap y ((iso e).hom m) = imageMap x m := by
  constructor
  · rintro rfl
    exact imageMap_mapFrame e x
  · intro h
    apply frame_ext
    intro m
    obtain ⟨a, rfl⟩ := (iso e).toLinearEquiv.surjective m
    exact (imageMap_mapFrame e x a).trans (h a).symm

lemma imageLattice_mapFrame (e : P ⟶ Q) (x : Frame P (inverted A)) :
    imageLattice (mapFrame e x) = imageLattice x := by
  apply Subtype.ext
  ext v
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨a, rfl⟩ := (iso e).toLinearEquiv.surjective m
    exact ⟨a, (imageMap_mapFrame e x a).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, imageMap_mapFrame e x m⟩

lemma exists_mapFrame (x : Frame P (inverted A)) :
    ∃ e : P ⟶ projective (imageLattice x), mapFrame e x = frame (imageLattice x) := by
  let e : P.M ≃ₗ[PowerSeries A] (imageLattice x).val :=
    LinearEquiv.ofInjective (imageMap x) (imageMap_injective x)
  refine ⟨e.toModuleIso, (mapFrame_iff _ _ _).mpr fun m => ?_⟩
  exact imageMap_frame (imageLattice x) (e m)

section ScalarExtension

variable {R S T U : CommRingCat.{u}} {P : Projective R r}

private def gen (f : R ⟶ S) (P : Projective R r) (m : P.M) : ((GLFrame.extend f r).obj P).M :=
  letI := f.hom.toAlgebra
  (1 : S) ⊗ₜ[R] m

private def column {f : R ⟶ S} (x : Frame P f) (m : P.M) : Fin r → S :=
  x.symm (gen f P m)

private lemma column_map {Q : Projective R r} (e : P ⟶ Q) {f : R ⟶ S}
    (x : Frame P f) (m : P.M) : column (mapFrame e x) ((iso e).hom m) = column x m := by
  let u := (iso ((GLFrame.extend f r).map e)).toLinearEquiv
  have h : u (gen f P m) = gen f Q ((iso e).hom m) :=
    ModuleCat.ExtendScalars.map_tmul f.hom (iso e).hom 1 m
  exact congrArg x.symm (u.symm_apply_eq.mpr h.symm)

private lemma column_standard (f : R ⟶ S) (v : Fin r → R) :
    column (standardFrame f r) v = fun i => f.hom (v i) := by
  let := f.hom.toAlgebra
  change TensorProduct.piScalarRight R S S (Fin r) ((1 : S) ⊗ₜ[R] v) = _
  rw [piScalarRight_apply, piScalarRightHom_tmul]
  funext i
  exact (Algebra.smul_def (v i) (1 : S)).trans (mul_one _)

private lemma column_rebase (f : R ⟶ S) (g : S ⟶ T) (x : Frame P (f ≫ g)) (m : P.M) :
    column (rebase P f g x) (gen f P m) = column x m := by
  let u := (iso (GLFrame.comp P f g)).toLinearEquiv
  have h : u (gen (f ≫ g) P m) = gen g _ (gen f P m) :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom g.hom P.M m
  exact congrArg x.symm (u.symm_apply_eq.mpr h.symm)

private lemma column_restrict {f : R ⟶ S} (g : S ⟶ T) (x : Frame P f) (m : P.M) :
    column (GLFrame.restrict g x) m = fun i => g.hom (column x m i) := by
  rw [← column_rebase f g, GLFrame.restrict, Equiv.apply_symm_apply]
  have h := column_map (P := GLFrame.standard S r) (Q := (GLFrame.extend f r).obj P)
    x.toModuleIso (standardFrame g r) (column x m)
  have he : (iso (P := GLFrame.standard S r) (Q := (GLFrame.extend f r).obj P)
      x.toModuleIso).hom (column x m) = gen f P m := x.apply_symm_apply _
  rw [he, column_standard] at h
  exact h

private lemma column_transport {i j : R ⟶ S} (h : i = j) (x : Frame P i) (m : P.M) :
    column (f := j) (h ▸ x) m = column x m := by subst j; rfl

private lemma column_liftFrame (f : R ⟶ S) {i : R ⟶ T} (j : S ⟶ U) (g : T ⟶ U)
    (h : i ≫ g = f ≫ j) (x : Frame P i) (m : P.M) :
    column (liftFrame f j g h x) (gen f P m) = fun a => g.hom (column x m a) := by
  rw [liftFrame, column_rebase, column_transport h, column_restrict]

private lemma gen_induction (f : R ⟶ S) (P : Projective R r)
    (v : ((GLFrame.extend f r).obj P).M) {motive : ((GLFrame.extend f r).obj P).M → Prop}
    (base : ∀ a, motive (gen f P a))
    (smul : ∀ (s : S) w, motive w → motive (s • w))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive v := by
  let := f.hom.toAlgebra
  have h : IsBaseChange S (TensorProduct.mk R S P.M 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl _ _) (fun _ => rfl)
  exact h.inductionOn (motive := motive) v base smul add

end ScalarExtension

variable {B : Type u} [CommRing B]

abbrev onDisc (f : A →+* B) : discRing A ⟶ discRing B := CommRingCat.ofHom (PowerSeries.map f)

abbrev onPunctured (f : A →+* B) : CommRingCat.of (LaurentSeries A) ⟶
    CommRingCat.of (LaurentSeries B) := CommRingCat.ofHom (changeLaurent f)

lemma onDisc_comm (f : A →+* B) : inverted A ≫ onPunctured f = onDisc f ≫ inverted B := by
  apply CommRingCat.hom_ext
  exact RingHom.ext (changeLaurent_disc f)

lemma imageLattice_liftFrame (f : A →+* B) (x : Frame P (inverted A)) :
    imageLattice (liftFrame (onDisc f) (inverted B) (onPunctured f) (onDisc_comm f) x) =
      Lattice.map f (imageLattice x) := by
  let y := liftFrame (onDisc f) (inverted B) (onPunctured f) (onDisc_comm f) x
  have h (m : P.M) : imageMap y (gen (onDisc f) P m) = mapColumns f (imageMap x m) :=
    column_liftFrame _ _ _ _ x m
  apply Subtype.ext
  change LinearMap.range (imageMap y) = extend f (LinearMap.range (imageMap x))
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine gen_induction (onDisc f) P v
      (motive := fun v => imageMap y v ∈ extend f (LinearMap.range (imageMap x))) ?_ ?_ ?_
    · intro a
      rw [h]
      exact mapColumns_mem_extend f ⟨a, rfl⟩
    · intro s w hw
      rw [map_smul]
      exact Submodule.smul_mem _ s hw
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨_, h m⟩


section Framed

open _root_.AlgebraicGeometry

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

abbrev baseGL (k : CommRingCat.{u}) (r : ℕ) := group (discRing k) r

abbrev fromBase (A : CommAlgCat.{u} k) : discRing k ⟶ discRing A :=
  onDisc (algebraMap k A)

abbrev discIso (A : CommAlgCat.{u} k) (r : ℕ) :
    discGroup (baseGL k r) A ≅ group (discRing A) r := groupIso (fromBase A) r

def framedModule (F : Comparison.{u} r) (P : Projective (discRing A) r)
    (x : Frame P (inverted A)) : Framed (baseGL k r) A where
  P := ((F.functor (discRing A)).obj P).changeGroup (discIso A r).symm
  frame := (F.point P (inverted A)).symm x

lemma framedModule_mapFrame (F : Comparison.{u} r) {P Q : Projective (discRing A) r}
    (e : P ⟶ Q) (x : Frame P (inverted A)) :
    (framedModule (A := A) F P x).Rel (framedModule F Q (mapFrame e x)) := by
  refine ⟨FppfTorsor.Hom.changeGroup ((F.functor _).map e) (discIso A r).symm, ?_⟩
  change (F.point P (inverted A)).symm x ≫ (schemeIso ((F.functor _).map e)).hom =
    (F.point Q (inverted A)).symm (mapFrame e x)
  apply (F.point Q (inverted A)).injective
  rw [F.map_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma imageLattice_of_rel (F : Comparison.{u} r) {P Q : Projective (discRing A) r}
    (x : Frame P (inverted A)) (y : Frame Q (inverted A))
    (h : (framedModule (A := A) F P x).Rel (framedModule F Q y)) :
    imageLattice x = imageLattice y := by
  have := F.isEquivalence (discRing A)
  obtain ⟨e, he⟩ := h
  let i := (discIso A r).symm
  let t := F.functor (discRing A)
  let b : t.obj P ⟶ t.obj Q := ((t.obj P).changeGroupCancel i).symm ≫
    e.changeGroup i.symm ≫ (t.obj Q).changeGroupCancel i
  let a : P ⟶ Q := t.preimage b
  have ha : t.map a = b := t.map_preimage _
  have hb : (F.point P (inverted A)).symm x ≫ (schemeIso (t.map a)).hom =
      (F.point Q (inverted A)).symm y := by
    rw [ha]
    change _ ≫ 𝟙 _ ≫ e.iso.hom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    exact he
  have hx := congrArg (F.point Q (inverted A)) hb
  rw [F.map_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hx
  rw [← hx, imageLattice_mapFrame]

private def joinHom {S : Scheme.{u}} {G : GroupScheme S} {P Q T : FppfTorsor G}
    (a : P.Hom Q) (b : Q.Hom T) : P.Hom T :=
  (show P ⟶ Q from a) ≫ (show Q ⟶ T from b)

lemma exists_framedModule (F : Comparison.{u} r) (z : Framed (baseGL k r) A) :
    ∃ (P : Projective (discRing A) r) (x : Frame P (inverted A)),
      (framedModule (A := A) F P x).Rel z := by
  have := F.isEquivalence (discRing A)
  let t := F.functor (discRing A)
  let T : Torsor (discRing A) r := z.P.changeGroup (discIso A r)
  let P := t.objPreimage T
  let e : FppfTorsor.Hom (t.obj P) T := (t.objObjPreimageIso T).hom
  let a : Point (t.obj P) (inverted A) := z.frame ≫ e.iso.inv
  refine ⟨P, F.point P (inverted A) a,
    joinHom (e.changeGroup (discIso A r).symm) (z.P.changeGroupCancel (discIso A r)), ?_⟩
  change (F.point P (inverted A)).symm (F.point P (inverted A) a) ≫ e.iso.hom ≫ 𝟙 _ = _
  rw [Category.comp_id, Equiv.symm_apply_apply]
  let w : Point T (inverted A) := z.frame
  change (w ≫ e.iso.inv) ≫ e.iso.hom = w
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

def toClass (F : Comparison.{u} r) (A : CommAlgCat.{u} k) (L : Lattice r A) :
    Grassmannian (baseGL k r) A :=
  Quotient.mk _ (framedModule (A := A) F (projective L) (frame L))

lemma toClass_eq (F : Comparison.{u} r) {P : Projective (discRing A) r}
    (x : Frame P (inverted A)) :
    Quotient.mk _ (framedModule (A := A) F P x) = toClass F A (imageLattice x) := by
  obtain ⟨e, he⟩ := exists_mapFrame x
  have h := framedModule_mapFrame (A := A) F e x
  rw [he] at h
  exact Quotient.sound h

lemma toClass_bijective (F : Comparison.{u} r) (A : CommAlgCat.{u} k) :
    Function.Bijective (toClass F A) := by
  constructor
  · intro L M h
    have hm := imageLattice_of_rel (A := A) F (frame L) (frame M) (Quotient.exact h)
    rwa [imageLattice_frame, imageLattice_frame] at hm
  · intro z
    refine Quotient.inductionOn z fun a => ?_
    obtain ⟨P, x, hx⟩ := exists_framedModule F a
    exact ⟨imageLattice x, (toClass_eq (A := A) F x).symm.trans (Quotient.sound hx)⟩

private lemma group_triangle (F : Comparison.{u} r) {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) (c : R ⟶ T) (h : a ≫ b = c)
    (w : Spec.map b ≫ Spec.map a = Spec.map c) :
    (baseChange (Spec.map b)).mapIso (groupIso a r).symm ≪≫
        Descent.pullbackComparison (Spec.map a) (Spec.map b) (Spec.map c) w (group R r) =
      groupIso b r ≪≫ (groupIso c r).symm := by
  subst c
  let i := (baseChange (Spec.map b)).mapIso (groupIso a r)
  have H := congrArg (fun e => i.symm ≪≫ e ≪≫ (groupIso (a ≫ b) r).symm) (F.group_comp a b)
  change i.symm ≪≫ _ = _
  simp only [← Iso.trans_assoc, show (baseChange (Spec.map b)).mapIso (groupIso a r) = i
    from rfl, Iso.symm_self_id, Iso.refl_trans] at H
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using H.symm

private lemma disc_triangle (F : Comparison.{u} r) (f : A ⟶ B) :
    (baseChange (discSpecMap f).left).mapIso (discIso A r).symm ≪≫
      Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
        (Over.w (discSpecMap f)) (baseGL k r) =
    groupIso (onDisc f.hom.toRingHom) r ≪≫ (discIso B r).symm := by
  refine group_triangle F (fromBase A) (onDisc f.hom.toRingHom) (fromBase B) ?_
    (Over.w (discSpecMap f))
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (PowerSeries.map f.hom.toRingHom
    (PowerSeries.map (algebraMap k A) x)) =
      PowerSeries.coeff n (PowerSeries.map (algebraMap k B) x)
  simp

private def transportGroup {S : Scheme.{u}} {G H : GroupScheme S} (P : FppfTorsor G)
    {i j : G ≅ H} (h : i = j) : (P.changeGroup i).Hom (P.changeGroup j) where
  iso := Iso.refl _
  equivariant := by subst j; simp

set_option maxHeartbeats 600000 in
lemma framedModule_natural (F : Comparison.{u} r) (f : A ⟶ B) (P : Projective (discRing A) r)
    (x : Frame P (inverted A)) :
    ((framedModule (A := A) F P x).map f).Rel
      (framedModule (A := B) F ((GLFrame.extend (onDisc f.hom.toRingHom) r).obj P)
        (liftFrame (onDisc f.hom.toRingHom) (inverted B) (onPunctured f.hom.toRingHom)
          (onDisc_comm f.hom.toRingHom) x)) := by
  let D := onDisc f.hom.toRingHom
  let C := onPunctured f.hom.toRingHom
  let Q := (F.functor _).obj P
  let Q' := Q.pullback (discSpecMap f).left
  let a := (discIso A r).symm
  let b := (discIso B r).symm
  let d := Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left (discSpec B).hom
    (Over.w (discSpecMap f)) (baseGL k r)
  let u := (Q.changeGroupPullback a (discSpecMap f).left).changeGroup d
  let v := Q'.changeGroupTrans ((baseChange (discSpecMap f).left).mapIso a) d
  let w := transportGroup Q' (disc_triangle F f)
  let z := (Q'.changeGroupTrans (groupIso D r) b).symm
  let t := (F.transport.iso D).hom.app P
  let j := FppfTorsor.Hom.changeGroup t b
  refine ⟨joinHom u (joinHom v (joinHom w (joinHom z j))), ?_⟩
  let p := (F.point P (inverted A)).symm x
  let R := (GLFrame.extend D r).obj P
  let h := onDisc_comm f.hom.toRingHom
  change liftPoint D (inverted B) C h p ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (schemeIso t).hom =
    (F.point R (inverted B)).symm (liftFrame D (inverted B) C h x)
  simp only [Category.id_comp]
  apply (F.point R (inverted B)).injective
  rw [Equiv.apply_symm_apply]
  exact (F.transport.point P D (inverted A) (inverted B) C h p).trans
    (congrArg (liftFrame D (inverted B) C h) ((F.point P (inverted A)).apply_symm_apply x))

lemma toClass_natural (F : Comparison.{u} r) (f : A ⟶ B) (L : Lattice r A) :
    mapGrassmannian (baseGL k r) f (toClass F A L) =
      toClass F B (Lattice.map f.hom.toRingHom L) := by
  have h := framedModule_natural F f (projective L) (frame L)
  refine (Quotient.sound h).trans ?_
  refine (toClass_eq (A := B) F _).trans ?_
  rw [imageLattice_liftFrame, imageLattice_frame]

end Framed

end Lattice

theorem latticeComparisonOfFrames (h : GLFrame.ComparisonStatement.{u}) :
    LatticeComparisonStatement.{u} := by
  intro k r G
  obtain ⟨F⟩ := h r
  let e (A : CommAlgCat.{u} k) : Lattice r A ≃ Grassmannian G A :=
    Equiv.ofBijective _ (Lattice.toClass_bijective F A)
  refine ⟨e, ?_⟩
  intro A B f x
  have hn : mapGrassmannian G f (e A ((e A).symm x)) =
      e B (Lattice.map f.hom.toRingHom ((e A).symm x)) := Lattice.toClass_natural F f _
  rw [Equiv.apply_symm_apply] at hn
  rw [hn, Equiv.symm_apply_apply]
  rfl

/-- The lattice of a framed disc torsor commutes with arbitrary changes of coefficients. -/
theorem latticeComparison : LatticeComparisonStatement.{u} :=
  latticeComparisonOfFrames GLFrame.comparison

end Langlands.GroupScheme.Loop

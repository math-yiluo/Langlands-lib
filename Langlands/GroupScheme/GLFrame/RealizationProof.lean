import Langlands.GroupScheme.GLFrame.Realization
import Langlands.GroupScheme.GLFrame.RepresentationProof
import Langlands.AlgebraicGeometry.AffinePointGluing
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Mathlib.RingTheory.TensorProduct.Pi

/-! # The scheme of frames as a left torsor -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace Langlands.GroupScheme.GLFrame
namespace RealizationProof

set_option backward.isDefEq.respectTransparency false

variable {R S T : CommRingCat.{u}} {r : ℕ} {P Q U : Projective R r} {f : R ⟶ S}

section Frames

theorem act_one (x : Frame P f) : act 1 x = x := by
  rw [act, inv_one, map_one]
  rfl

theorem act_mul (a b : GL (Fin r) S) (x : Frame P f) :
    act (a * b) x = act a (act b x) := by
  rw [act, mul_inv_rev, map_mul]
  rfl

/-- The inverse of the translating matrix acts as `x.symm ∘ y`. -/
theorem unique_translate (x y : Frame P f) : ∃! a : GL (Fin r) S, act a x = y := by
  let e : GL (Fin r) S ≃ ((Fin r → S) ≃ₗ[S] (Fin r → S)) :=
    (Equiv.inv _).trans (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).toEquiv
  have h (a : GL (Fin r) S) : act a x = y ↔ e a = y.trans x.symm := by
    change (e a).trans x = y ↔ _
    constructor
    · rintro rfl
      ext v
      simp
    · intro h
      rw [h]
      ext v
      simp
  exact ⟨e.symm (y.trans x.symm), (h _).2 (e.apply_symm_apply _),
    fun a ha => e.injective ((h a).1 ha |>.trans (e.apply_symm_apply _).symm)⟩

theorem map_id (x : Frame P f) : mapFrame (𝟙 P) x = x := by
  unfold mapFrame
  rw [(extend f r).map_id]
  rfl

theorem map_comp (e : P ⟶ Q) (d : Q ⟶ U) (x : Frame P f) :
    mapFrame (e ≫ d) x = mapFrame d (mapFrame e x) := by
  unfold mapFrame
  rw [(extend f r).map_comp]
  rfl

theorem map_act (e : P ⟶ Q) (a : GL (Fin r) S) (x : Frame P f) :
    mapFrame e (act a x) = act a (mapFrame e x) := rfl

/-- Testing on vectors from the preceding algebra suffices since they contain the basis. -/
theorem on_vectors (g : S ⟶ T) {h : R ⟶ T} {x y : Frame P h}
    (he : ∀ v : Fin r → S, x (g.hom ∘ v) = y (g.hom ∘ v)) : x = y := by
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun T (Fin r)).ext
  intro i
  have hi : g.hom ∘ Pi.single i 1 = (Pi.basisFun T (Fin r)) i := by
    ext j
    by_cases hji : j = i <;> simp [hji]
  rw [← hi]
  exact he _

theorem restrict_vector (g : S ⟶ T) (x : Frame P f) (v : Fin r → S) :
    let := g.hom.toAlgebra
    restrict g x (g.hom ∘ v) = (iso (comp P f g)).inv ((1 : T) ⊗ₜ[S] x v) := by
  let := g.hom.toAlgebra
  have hs : standardFrame g r (g.hom ∘ v) = (1 : T) ⊗ₜ[S] v :=
    TensorProduct.piScalarRight_symm_algebraMap S T (Fin r) (N := T) v
  change (iso (comp P f g)).inv
    ((ModuleCat.extendScalars g.hom).map x.toModuleIso.hom (standardFrame g r (g.hom ∘ v))) = _
  rw [hs]
  rfl

theorem restrict_act (g : S ⟶ T) (a : GL (Fin r) S) (x : Frame P f) :
    restrict g (act a x) = act (Matrix.GeneralLinearGroup.map g.hom a) (restrict g x) := by
  apply on_vectors g
  intro v
  have hm : (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map g.hom a)⁻¹).toLinearEquiv
      (g.hom ∘ v) = g.hom ∘ (Matrix.GeneralLinearGroup.toLin a⁻¹).toLinearEquiv v := by
    rw [← map_inv]
    exact funext fun i => (RingHom.map_mulVec g.hom (a⁻¹).val v i).symm
  conv_rhs => rw [act, LinearEquiv.trans_apply, hm, restrict_vector]
  rw [restrict_vector]
  rfl

theorem restrict_map (g : S ⟶ T) (e : P ⟶ Q) (x : Frame P f) :
    restrict g (mapFrame e x) = mapFrame e (restrict g x) := by
  let := g.hom.toAlgebra
  apply on_vectors g
  intro v
  conv_rhs => rw [mapFrame, LinearEquiv.trans_apply, restrict_vector]
  rw [restrict_vector]
  have h := (ModuleCat.extendScalarsComp f.hom g.hom).inv.naturality (iso e).hom
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) ((1 : T) ⊗ₜ[S] x v)

end Frames

section Affine

variable {A B : CommAlgCat.{u} R}

theorem restrictAlg_act (g : A ⟶ B) (a : GL (Fin r) A) (x : Frame P (test A)) :
    restrictAlg g (act a x) = act (Matrix.GeneralLinearGroup.map g.hom.toRingHom a)
      (restrictAlg g x) := by
  unfold restrictAlg
  rw [restrict_act]
  exact transport_act (test_comp g) _ _
where
  transport_act {T : CommRingCat.{u}} {k l : R ⟶ T} (h : k = l)
      (b : GL (Fin r) T) (y : Frame P k) :
      (h ▸ act b y : Frame P l) = act b (h ▸ y : Frame P l) := by cases h; rfl

theorem restrictAlg_map (g : A ⟶ B) (e : P ⟶ Q) (x : Frame P (test A)) :
    restrictAlg g (mapFrame e x) = mapFrame e (restrictAlg g x) := by
  unfold restrictAlg
  rw [restrict_map]
  exact transport_map e (test_comp g) _
where
  transport_map {T : CommRingCat.{u}} (e : P ⟶ Q) {k l : R ⟶ T} (h : k = l)
      (y : Frame P k) : (h ▸ mapFrame e y : Frame Q l) = mapFrame e (h ▸ y : Frame P l) := by
    cases h
    rfl

abbrev sp (A : CommAlgCat.{u} R) := (algSpec R).obj (op A)

/-- Affine scheme points of the representing spectrum classify frames. -/
def points (C : Coordinates P) (A : CommAlgCat.{u} R) :
    (sp A ⟶ sp C.A) ≃ Frame P (test A) :=
  algSpec.fullyFaithful.homEquiv.symm.trans (Quiver.Hom.opEquiv.symm.trans (C.point A))

theorem points_natural (C : Coordinates P) (g : A ⟶ B) (x : sp A ⟶ sp C.A) :
    points C B ((algSpec R).map g.op ≫ x) = restrictAlg g (points C A x) := by
  change C.point B (algSpec.fullyFaithful.preimage ((algSpec R).map g.op ≫ x)).unop = _
  rw [algSpec.fullyFaithful.preimage_comp, algSpec.fullyFaithful.preimage_map]
  exact C.natural g (algSpec.fullyFaithful.preimage x).unop

open Langlands.AlgebraicGeometry.AffinePoints

variable {X Y : Over (Spec R)}

theorem ext_affine {p q : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} R) (x : sp A ⟶ X), x ≫ p = x ≫ q) : p = q :=
  over_hom_ext (R := R) fun A _ _ => h (CommAlgCat.of R A)

/-- Glue a natural operation on points indexed by bundled test algebras. -/
theorem realize (F : ∀ (A : CommAlgCat.{u} R), (sp A ⟶ X) → (sp A ⟶ Y))
    (h : ∀ {A B : CommAlgCat.{u} R} (g : A ⟶ B) (x : sp A ⟶ X),
      F B ((algSpec R).map g.op ≫ x) = (algSpec R).map g.op ≫ F A x) :
    ∃ p : X ⟶ Y, ∀ (A : CommAlgCat.{u} R) (x : sp A ⟶ X), x ≫ p = F A x := by
  obtain ⟨p, hp⟩ := exists_over_hom (R := R) (X := X) (Y := Y)
    (fun A _ _ => F (CommAlgCat.of R A))
    (fun _ _ _ _ _ _ g x => h (CommAlgCat.ofHom g) x)
  exact ⟨p, fun A => hp A⟩

end Affine

section Shear

/-- Unique translations on affine tests glue to a difference morphism on the square. -/
theorem shear {G : GroupScheme (Spec R)} {X : Over (Spec R)} [ModObj G.X X]
    (h : ∀ (A : CommAlgCat.{u} R) (x y : sp A ⟶ X), ∃! a : sp A ⟶ G.X, a • x = y) :
    IsIso (ModObj.leftSMul G.X X) := by
  let d (A : CommAlgCat.{u} R) (x y : sp A ⟶ X) := (h A x y).exists.choose
  have hd (A : CommAlgCat.{u} R) (x y : sp A ⟶ X) : d A x y • x = y :=
    (h A x y).exists.choose_spec
  obtain ⟨δ, hδ⟩ := realize (X := X ⊗ X) (Y := G.X)
    (fun A z => d A (z ≫ fst X X) (z ≫ snd X X)) (by
      intro A B g z
      simp only [Category.assoc]
      apply (h B _ _).unique (hd B _ _)
      rw [← ModObj.comp_smul, hd])
  refine ModObj.isIso_leftSMul_iff.mpr fun Z x y => ⟨lift x y ≫ δ, ?_, ?_⟩
  · apply ext_affine
    intro A z
    rw [ModObj.comp_smul, ← Category.assoc, comp_lift, hδ, lift_fst, lift_snd, hd]
  · intro a ha
    apply ext_affine
    intro A z
    rw [← Category.assoc, comp_lift, hδ, lift_fst, lift_snd]
    apply (h A _ _).unique _ (hd A _ _)
    rw [← ModObj.comp_smul, ha]

end Shear

section Action

variable (C : Coordinates P)

abbrev matrices (r : ℕ) (A : CommAlgCat.{u} R) := GeneralLinear.affinePointsEquiv (Fin r) R A

/-- Represent the matrix action and verify the action diagrams on affine tests. -/
theorem exists_action : ∃ a : ModObj (group R r).X (sp C.A),
    letI := a
    ∀ (A : CommAlgCat.{u} R) (b : sp A ⟶ (group R r).X) (x : sp A ⟶ sp C.A),
      points C A (b • x) = act (matrices r A b) (points C A x) := by
  let G := (group R r).X
  let X := sp C.A
  obtain ⟨m, hm⟩ := realize (X := G ⊗ X) (Y := X)
    (fun A z => (points C A).symm (act (matrices r A (z ≫ fst G X))
      (points C A (z ≫ snd G X)))) (by
      intro A B g z
      apply (points C B).injective
      simp only [Equiv.apply_symm_apply, Category.assoc, points_natural,
        matrices, GeneralLinear.affinePointsEquiv_naturality, restrictAlg_act])
  have h (A : CommAlgCat.{u} R) (b : sp A ⟶ G) (x : sp A ⟶ X) :
      points C A (lift b x ≫ m) = act (matrices r A b) (points C A x) := by
    rw [hm, lift_fst, lift_snd, Equiv.apply_symm_apply]
  refine ⟨schemeActionOfPointLaws (H := group R r) m ?_ ?_, h⟩
  · intro Z x
    refine ext_affine fun A z => (points C A).injective ?_
    rw [← Category.assoc, comp_lift, MonObj.comp_one, h, map_one, act_one]
  · intro Z b c x
    refine ext_affine fun A z => (points C A).injective ?_
    simp only [← Category.assoc, comp_lift, MonObj.comp_mul, h, map_mul]
    exact act_mul _ _ _

/-- The representing spectrum, with the left action by inverse precomposition. -/
def torsor : Torsor R r where
  X := sp C.A
  action := (exists_action C).choose
  flat := ((flat_and_surjective_SpecMap_iff (test C.A)).mpr C.flat).1
  lfp := (LocallyOfFinitePresentation.SpecMap_iff (test C.A)).mpr C.fp
  surjective := ((flat_and_surjective_SpecMap_iff (test C.A)).mpr C.flat).2
  isIso_leftSMul := by
    let := (exists_action C).choose
    apply shear (G := group R r)
    intro A x y
    obtain ⟨a, ha, hu⟩ := unique_translate (points C A x) (points C A y)
    have h := (exists_action C).choose_spec A
    refine ⟨(matrices r A).symm a, (points C A).injective ?_, fun b hb => ?_⟩
    · rw [h, MulEquiv.apply_symm_apply, ha]
    · apply (matrices r A).injective
      rw [MulEquiv.apply_symm_apply]
      apply hu
      rw [← h, hb]

theorem points_smul (A : CommAlgCat.{u} R) (a : sp A ⟶ (group R r).X)
    (x : sp A ⟶ (torsor C).X) :
    points C A (a • x) = act (matrices r A a) (points C A x) :=
  (exists_action C).choose_spec A a x

end Action

section Arrows

variable (C : Coordinates P) (D : Coordinates Q) (E : Coordinates U)

theorem exists_map (e : P ⟶ Q) : ∃ p : (torsor C).X ⟶ (torsor D).X,
    ∀ (A : CommAlgCat.{u} R) (x : sp A ⟶ (torsor C).X),
      points D A (x ≫ p) = mapFrame e (points C A x) := by
  obtain ⟨p, hp⟩ := realize (X := sp C.A) (Y := sp D.A)
    (fun A x => (points D A).symm (mapFrame e (points C A x))) (by
      intro A B g x
      apply (points D B).injective
      rw [Equiv.apply_symm_apply, points_natural, points_natural,
        Equiv.apply_symm_apply, restrictAlg_map])
  refine ⟨p, fun A x => ?_⟩
  rw [hp, Equiv.apply_symm_apply]

def induced (e : P ⟶ Q) : (torsor C).X ⟶ (torsor D).X := (exists_map C D e).choose

theorem points_induced (e : P ⟶ Q) (A : CommAlgCat.{u} R) (x : sp A ⟶ (torsor C).X) :
    points D A (x ≫ induced C D e) = mapFrame e (points C A x) :=
  (exists_map C D e).choose_spec A x

theorem induced_id : induced C C (𝟙 P) = 𝟙 (torsor C).X := by
  refine ext_affine fun A x => (points C A).injective ?_
  rw [points_induced, map_id, Category.comp_id]

theorem induced_comp (e : P ⟶ Q) (d : Q ⟶ U) :
    induced C E (e ≫ d) = induced C D e ≫ induced D E d := by
  refine ext_affine fun A x => (points E A).injective ?_
  rw [points_induced, ← Category.assoc, points_induced, points_induced, map_comp]

/-- Transport along a module isomorphism, with inverse induced by its inverse. -/
def arrow (e : P ⟶ Q) : FppfTorsor.Hom (torsor C) (torsor D) where
  iso := {
    hom := induced C D e
    inv := induced D C (Groupoid.inv e)
    hom_inv_id := by rw [← induced_comp, Groupoid.comp_inv, induced_id]
    inv_hom_id := by rw [← induced_comp, Groupoid.inv_comp, induced_id] }
  equivariant := by
    intro Z a x
    refine ext_affine fun A z => (points D A).injective ?_
    change points D A (z ≫ (a • x) ≫ induced C D e) =
      points D A (z ≫ (a • (x ≫ induced C D e)))
    rw [← Category.assoc, ModObj.comp_smul z a x, ModObj.comp_smul z a (x ≫ induced C D e),
      ← Category.assoc, points_induced, points_smul, points_smul, points_induced, map_act]

def toTorsor (c : ∀ P : Projective R r, Coordinates P) : Projective R r ⥤ Torsor R r where
  obj P := torsor (c P)
  map {P Q} e := arrow (c P) (c Q) e
  map_id P := by
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    exact induced_id (c P)
  map_comp {P Q U} e d := by
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    exact induced_comp (c P) (c Q) (c U) e d

end Arrows

/-- Regard a ring homomorphism as specifying the test algebra. -/
abbrev algebra (f : R ⟶ S) : CommAlgCat.{u} R :=
  letI := f.hom.toAlgebra
  CommAlgCat.of R S

def changeTest (f : R ⟶ S) (g : S ⟶ T) : algebra f ⟶ algebra (f ≫ g) :=
  letI := f.hom.toAlgebra
  letI := (f ≫ g).hom.toAlgebra
  CommAlgCat.ofHom ({ g.hom with commutes' := fun _ => rfl } : S →ₐ[R] T)

/-- The coordinates for a fixed rank yield a simultaneous realization over every base. -/
def ofCoordinates (c : ∀ {R : CommRingCat.{u}} (P : Projective R r), Coordinates P) :
    Realization.{u} r where
  functor R := toTorsor (R := R) c
  point P f := points (c P) (algebra f)
  natural P f g x := points_natural (c P) (changeTest f g) x
  equivariant P f a x := points_smul (c P) (algebra f) a x
  map_point {_ _ P Q} e f x := points_induced (c P) (c Q) e (algebra f) x

end RealizationProof

/-- Affine fppf coordinates suffice to realize the frame functors by scheme torsors. -/
theorem realization_of_representation (h : RepresentationStatement.{u}) :
    RealizationStatement.{u} :=
  fun r => ⟨RealizationProof.ofCoordinates fun {R} P => (h R r P).some⟩

/-- The frame functors over affine bases are realized by scheme torsors. -/
theorem realization : RealizationStatement.{u} :=
  realization_of_representation representation

end Langlands.GroupScheme.GLFrame

import Langlands.Ngo.ToralTwist.FramedGluing
import Langlands.Ngo.AffineTwistProof
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.VectorGroupQuotient
import Langlands.AlgebraicGeometry.Morphisms.FppfLocalAtTarget
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # An auxiliary affine cover by linear frames -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped Matrix CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.Ngo.GradeDescent

variable {S : Scheme.{u}} {k : Type u} [Field k] (f : S ⟶ Spec (CommRingCat.of k))
  {D : Type v} [Group D] {n : ℕ} {T W Z : Over S}

abbrev Mat (n : ℕ) (T : Over S) := GL (Fin n) Γ(T.left, ⊤)
abbrev Col (n : ℕ) (T : Over S) := Fin n → Γ(T.left, ⊤)

abbrev matRes (g : W ⟶ T) (x : Mat n T) : Mat n W := Matrix.GeneralLinearGroup.map g.left.appTop.hom x
abbrev colRes (g : W ⟶ T) (x : Col n T) : Col n W := fun i => g.left.appTop (x i)

lemma matRes_comp (g : W ⟶ T) (h : Z ⟶ W) (x : Mat n T) :
    matRes h (matRes g x) = matRes (h ≫ g) x := by
  simp only [matRes, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

lemma colRes_comp (g : W ⟶ T) (h : Z ⟶ W) (x : Col n T) :
    colRes h (colRes g x) = colRes (h ≫ g) x := by
  rfl

lemma matRes_id (x : Mat n T) : matRes (𝟙 T) x = x := by
  simp only [matRes, Over.id_left, Scheme.Hom.id_appTop]
  rfl

lemma colRes_id (x : Col n T) : colRes (𝟙 T) x = x := by
  rfl

lemma colRes_mulVec (g : W ⟶ T) (x : Mat n T) (y : Col n T) :
    colRes g (x.val *ᵥ y) = (matRes g x).val *ᵥ colRes g y := by
  funext i
  simp [colRes, matRes, Matrix.mulVec, dotProduct]

def matrices (n : ℕ) : Model (S := S) (Mat n) matRes where
  obj := (Over.pullback f).obj (GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)).X
  point T := ((Over.mapPullbackAdj f).homEquiv T _).symm.trans
    (GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of k) ((Over.map f).obj T)).toEquiv
  nat g x := by
    simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm]
    exact GeneralLinear.pointsEquiv_naturality ((Over.map f).map g) _

def columns (n : ℕ) : Model (S := S) (Col n) colRes where
  obj := (Over.pullback f).obj (VectorGroup.groupScheme (CommRingCat.of k) n).X
  point T := ((Over.mapPullbackAdj f).homEquiv T _).symm.trans
    ((VectorGroup.coordinates (CommRingCat.of k) n ((Over.map f).obj T)).toEquiv.trans
      Multiplicative.toAdd)
  nat g x := by
    simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm]
    exact VectorGroup.coordinates_comp ((Over.map f).map g) _

def scalar (T : Over S) : k →+* Γ(T.left, ⊤) :=
  (T.hom ≫ f).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

def scale (R : D →* GL (Fin n) k) (T : Over S) : D →* Mat n T :=
  (Matrix.GeneralLinearGroup.map (scalar f T)).comp R

lemma scale_nat (R : D →* GL (Fin n) k) (g : W ⟶ T) (d : D) :
    matRes g (scale f R T d) = scale f R W d := by
  have h : g.left ≫ T.hom ≫ f = W.hom ≫ f := by rw [← Category.assoc, Over.w]
  unfold scale scalar
  rw [← h, Scheme.Hom.comp_appTop g.left]
  rfl

namespace Matrices

variable (R : D →* GL (Fin n) k)

/-- Left translation by the representation matrix of a group element. -/
def translate (d : D) : (matrices f n).obj ⟶ (matrices f n).obj :=
  ((matrices f n).point _).symm (scale f R _ d * (matrices f n).point _ (𝟙 _))

lemma point_translate (d : D) (x : T ⟶ (matrices f n).obj) :
    (matrices f n).point T (x ≫ translate f R d) = scale f R T d * (matrices f n).point T x := by
  rw [translate, (matrices f n).nat, Equiv.apply_symm_apply, matRes, map_mul, ← matRes,
    scale_nat, ← matRes, ← (matrices f n).nat, Category.comp_id]

lemma translate_one : translate f R 1 = 𝟙 _ := by
  apply ((matrices f n).point _).injective
  rw [translate, Equiv.apply_symm_apply, map_one, one_mul]

lemma translate_mul (d e : D) :
    translate f R (d * e) = translate f R e ≫ translate f R d := by
  apply ((matrices f n).point _).injective
  rw [point_translate, translate, translate, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    map_mul, mul_assoc]

def action : D →* Aut (matrices f n).obj where
  toFun d := .of
    { hom := translate f R d
      inv := translate f R d⁻¹
      hom_inv_id := by rw [← translate_mul, inv_mul_cancel, translate_one]
      inv_hom_id := by rw [← translate_mul, mul_inv_cancel, translate_one] }
  map_one' := by apply Aut.ext; apply Iso.ext; exact translate_one f R
  map_mul' d e := by apply Aut.ext; apply Iso.ext; exact translate_mul f R d e

lemma smooth : Smooth (matrices f n).obj.hom := by
  exact MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ f)
    (GeneralLinear.smoothStatement (Fin n) (CommRingCat.of k))

lemma affine : IsAffineHom (matrices f n).obj.hom := by
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback _ f)
    (GeneralLinear.isAffineHom_groupScheme (Fin n) (CommRingCat.of k))

end Matrices

variable (ρ : EtaleRightTorsor S D) (R : D →* GL (Fin n) k)

/-- The test points of the auxiliary affine smooth cover in an outer frame. -/
structure Frames where
  X : Scheme.{u}
  p : X ⟶ S
  affine : IsAffineHom p
  smooth : Smooth p
  surj : Surjective p
  matrix {T : Over S} : ρ.F.obj (op T) → (T ⟶ Over.mk p) ≃ Mat n T
  nat {T W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op T)) (a : T ⟶ Over.mk p) :
    matrix (ρ.F.map g.op s) (g ≫ a) = matRes g (matrix s a)
  change {T : Over S} (s : ρ.F.obj (op T)) (d : D) (a : T ⟶ Over.mk p) :
    matrix (ρ.act s (LocallyConstant.const T.left d)) a = scale f R T d⁻¹ * matrix s a

attribute [instance] Frames.affine Frames.smooth Frames.surj

private lemma smooth_iso {Y Z : Over S} (e : Y ≅ Z) (h : Smooth Y.hom) : Smooth Z.hom := by
  rw [← e.inv.w]
  infer_instance

lemma frames_exist : Nonempty (Frames f ρ R) := by
  have := Matrices.affine (n := n) f
  obtain ⟨B, ha⟩ := affineTwist ρ (Matrices.action f R)
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  have hs : Smooth B.bundle.hom := by
    have (i : 𝒰.I₀) : Etale (𝒰.f i) := 𝒰.map_prop i
    let 𝒱 : Scheme.Cover Scheme.fppfPrecoverage S :=
      𝒰.changeProp (Q := @Flat ⊓ @LocallyOfFinitePresentation) (fun _ => ⟨inferInstance, inferInstance⟩)
    have : MorphismProperty.IsLocalAtTarget (@Smooth : MorphismProperty Scheme.{u})
        Scheme.fppfPrecoverage :=
      Langlands.AlgebraicGeometry.FppfLocal.isLocalAtTarget_fppfPrecoverage _
    apply MorphismProperty.IsLocalAtTarget.of_zeroHypercover 𝒱
    intro i
    let e := B.chartIso (h𝒰 i).some
    exact smooth_iso e (MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback _ (𝒰.f i)) (Matrices.smooth f))
  have hp : Surjective B.bundle.hom := by
    constructor
    intro z
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq z
    let a := B.chart (h𝒰 i).some (((matrices f n).point _).symm 1)
    exact ⟨a.left y, congrArg (fun t : (𝒰.X i ⟶ S) => t y) a.w⟩
  refine ⟨⟨B.bundle.left, B.bundle.hom, ha, hs, hp,
    fun {T} s => (B.chart s).symm.trans ((matrices f n).point T), ?_, ?_⟩⟩
  · intro T W g s a
    obtain ⟨x, rfl⟩ := (B.chart s).surjective a
    change (matrices f n).point W ((B.chart (ρ.F.map g.op s)).symm (g ≫ B.chart s x)) =
      matRes g ((matrices f n).point T ((B.chart s).symm (B.chart s x)))
    rw [← B.naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Model.nat]
  · intro T s d a
    let t := ρ.act s (LocallyConstant.const T.left d)
    obtain ⟨x, rfl⟩ := (B.chart t).surjective a
    change (matrices f n).point T ((B.chart t).symm (B.chart t x)) =
      scale f R T d⁻¹ * (matrices f n).point T ((B.chart s).symm (B.chart t x))
    rw [Equiv.symm_apply_apply]
    unfold t
    rw [B.changeFrame, Equiv.symm_apply_apply]
    change _ = _ * (matrices f n).point T (x ≫ Matrices.translate f R d)
    rw [Matrices.point_translate, map_inv, inv_mul_cancel_left]

namespace Frames

variable {f ρ R} (B : Frames f ρ R)

/-- The lift corresponding to the given outer frame. -/
def lift (s : ρ.F.obj (op T)) : T ⟶ Over.mk B.p := (B.matrix s).symm 1

@[simp] lemma matrix_lift (s : ρ.F.obj (op T)) : B.matrix s (B.lift s) = 1 :=
  Equiv.apply_symm_apply _ _

lemma lift_nat (g : W ⟶ T) (s : ρ.F.obj (op T)) : g ≫ B.lift s = B.lift (ρ.F.map g.op s) := by
  apply (B.matrix (ρ.F.map g.op s)).injective
  rw [B.nat, B.matrix_lift, B.matrix_lift, matRes, map_one]

end Frames

end Langlands.Ngo.GradeDescent

import Langlands.GroupScheme.GLFrame.Cocycle
import Langlands.CommutativeAlgebra.FinitePresentationFaithfulDescent
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Effective descent of a matrix cocycle -/

noncomputable section
universe u
open CategoryTheory TensorProduct

namespace Langlands.GroupScheme.GLFrame
namespace Descent

variable {R : CommRingCat.{u}} {r : ℕ} {A B S T : CommAlgCat.{u} R}

private def vec (g : S ⟶ T) : (Fin r → S) →ₗ[R] (Fin r → T) :=
  g.hom.toLinearMap.compLeft _

private lemma vec_comp (g : S ⟶ T) (x : A ⟶ S) (v : Fin r → A) :
    vec g (vec x v) = vec (x ≫ g) v := rfl

private lemma vec_id (v : Fin r → A) : vec (𝟙 A) v = v := rfl

private def move (C : Cocycle A r) (x y : A ⟶ S) : (Fin r → S) →ₗ[S] (Fin r → S) :=
  (Matrix.GeneralLinearGroup.toLin (C.matrix x y)).val

private lemma move_move (C : Cocycle A r) (x y z : A ⟶ S) (v : Fin r → S) :
    move C y z (move C x y v) = move C x z v := by
  unfold move
  rw [← C.cocycle x y z, map_mul]
  rfl

private lemma move_same (C : Cocycle A r) (x : A ⟶ S) (v : Fin r → S) :
    move C x x v = v := by
  have h : C.matrix x x = 1 := mul_left_cancel ((C.cocycle x x x).trans (mul_one _).symm)
  unfold move
  rw [h, map_one]
  rfl

private lemma vec_move (C : Cocycle A r) (g : S ⟶ T) (x y : A ⟶ S) (v : Fin r → S) :
    vec g (move C x y v) = move C (x ≫ g) (y ≫ g) (vec g v) := by
  unfold move
  rw [C.natural]
  funext i
  change g.hom (∑ j, C.matrix x y i j * v j) = ∑ j, g.hom (C.matrix x y i j) * g.hom (v j)
  simp only [map_sum, map_mul]

private abbrev prod (A B : CommAlgCat.{u} R) := CommAlgCat.of R (A ⊗[R] B)

private def left (A B : CommAlgCat.{u} R) : A ⟶ prod A B :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

private def right (A B : CommAlgCat.{u} R) : B ⟶ prod A B :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

private def pair (x : A ⟶ S) (y : B ⟶ S) : prod A B ⟶ S :=
  CommAlgCat.ofHom (Algebra.TensorProduct.productMap x.hom y.hom)

private lemma left_pair (x : A ⟶ S) (y : B ⟶ S) : left A B ≫ pair x y = x :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)

private lemma right_pair (x : A ⟶ S) (y : B ⟶ S) : right A B ≫ pair x y = y :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)

private lemma pair_eta (g : prod A B ⟶ S) : pair (left A B ≫ g) (right A B ≫ g) = g := by
  apply CommAlgCat.hom_ext
  change Algebra.TensorProduct.productMap (g.hom.comp Algebra.TensorProduct.includeLeft)
    (g.hom.comp Algebra.TensorProduct.includeRight) = g.hom
  ext <;> simp [← Algebra.TensorProduct.one_def]

private def columns (A B : CommAlgCat.{u} R) (r : ℕ) :
    A ⊗[R] (Fin r → B) ≃ₗ[R] (Fin r → prod A B) :=
  TensorProduct.piRight R R A (fun _ : Fin r => B)

/-- Evaluate tensors of vectors using one algebra map for each factor. -/
private def ev (x : A ⟶ S) (y : B ⟶ S) : A ⊗[R] (Fin r → B) →ₗ[R] (Fin r → S) :=
  (vec (pair x y)).comp (columns A B r).toLinearMap

private lemma ev_tmul (x : A ⟶ S) (y : B ⟶ S) (a : A) (v : Fin r → B) :
    ev x y (a ⊗ₜ[R] v) = x.hom a • vec y v := rfl

private lemma ev_univ (w : A ⊗[R] (Fin r → B)) :
    ev (left A B) (right A B) w = columns A B r w := by
  change vec (pair _ _) (columns A B r w) = _
  have h : pair (left A B) (right A B) = 𝟙 (prod A B) := by
    simpa using pair_eta (𝟙 (prod A B))
  rw [h, vec_id]

/-- The difference of the two pullbacks, with the first moved into the second frame. -/
private def diff (C : Cocycle A r) : (Fin r → A) →ₗ[R] (Fin r → prod A A) :=
  vec (right A A) - ((move C (left A A) (right A A)).restrictScalars R).comp (vec (left A A))

private lemma vec_diff (C : Cocycle A r) (y z : A ⟶ S) (v : Fin r → A) :
    vec (pair y z) (diff C v) = vec z v - move C y z (vec y v) := by
  change vec (pair y z) (vec (right A A) v - move C (left A A) (right A A) (vec (left A A) v)) = _
  rw [map_sub, vec_move, vec_comp, vec_comp, left_pair, right_pair]

private lemma compatible (C : Cocycle A r) (y z : A ⟶ S) (v : LinearMap.ker (diff C)) :
    vec z v.val = move C y z (vec y v.val) := by
  apply sub_eq_zero.mp
  rw [← vec_diff, LinearMap.mem_ker.mp v.property, map_zero]

/-- Evaluation of the base-changed difference on an arbitrary triple. -/
private lemma ev_diff (C : Cocycle A r) (x y z : A ⟶ S) (w : A ⊗[R] (Fin r → A)) :
    ev x (pair y z) ((diff C).lTensor A w) = ev x z w - move C y z (ev x y w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.lTensor_tmul, ev_tmul, vec_diff, smul_sub, ev_tmul, ev_tmul, map_smul]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    rw [add_sub_add_comm]

private lemma ev_diag (x : A ⟶ S) (w : A ⊗[R] (Fin r → A)) :
    ev x x w = vec x (ev (𝟙 A) (𝟙 A) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    funext i
    exact (map_mul x.hom a (v i)).symm
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- After base change, any compatible section is determined by its diagonal. -/
private lemma diagonal_injective (C : Cocycle A r) (w : A ⊗[R] (Fin r → A))
    (hw : (diff C).lTensor A w = 0) (h : ev (𝟙 A) (𝟙 A) w = 0) : w = 0 := by
  have e := ev_diff C (left A A) (left A A) (right A A) w
  rw [hw, map_zero, ev_diag, h, map_zero, map_zero, sub_zero, ev_univ] at e
  exact (columns A A r).injective (e.symm.trans (map_zero _).symm)

/-- Transport from the first factor gives the section with specified diagonal. -/
private def sectionOf (C : Cocycle A r) (v : Fin r → A) : A ⊗[R] (Fin r → A) :=
  (columns A A r).symm (move C (left A A) (right A A) (vec (left A A) v))

private lemma ev_sectionOf (C : Cocycle A r) (x y : A ⟶ S) (v : Fin r → A) :
    ev x y (sectionOf C v) = move C x y (vec x v) := by
  change vec (pair x y) (columns A A r ((columns A A r).symm _)) = _
  rw [LinearEquiv.apply_symm_apply, vec_move, vec_comp, left_pair, right_pair]

private lemma sectionOf_mem (C : Cocycle A r) (v : Fin r → A) :
    (diff C).lTensor A (sectionOf C v) = 0 := by
  apply (columns A (prod A A) r).injective
  let x := left A (prod A A)
  let g := right A (prod A A)
  have h := ev_diff C x (left A A ≫ g) (right A A ≫ g) (sectionOf C v)
  rw [pair_eta, ev_sectionOf, ev_sectionOf, move_move, sub_self] at h
  rw [map_zero, ← ev_univ]
  exact h

private lemma diag_subtype (C : Cocycle A r) (w : A ⊗[R] LinearMap.ker (diff C)) :
    ev (𝟙 A) (𝟙 A) ((LinearMap.ker (diff C)).subtype.lTensor A w) =
      (LinearMap.ker (diff C)).subtype.liftBaseChange A w := by
  induction w using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- Flatness identifies the extended kernel with the kernel of the extended difference.
The diagonal then identifies this last kernel with the free module. -/
private lemma cover_bijective [Module.Flat R A] (C : Cocycle A r) :
    Function.Bijective ((LinearMap.ker (diff C)).subtype.liftBaseChange A) := by
  have hex := Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map (diff C))
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
      (LinearMap.ker (diff C)).subtype (LinearMap.ker (diff C)).injective_subtype
    apply hi
    rw [map_zero]
    exact diagonal_injective C _ ((hex _).mpr ⟨w, rfl⟩) ((diag_subtype C w).trans hw)
  · intro v
    obtain ⟨w, hw⟩ := (hex _).mp (sectionOf_mem C v)
    refine ⟨w, ?_⟩
    rw [← diag_subtype, hw, ev_sectionOf, move_same, vec_id]

private def projectiveOf [Module.FaithfullyFlat R A] (M : ModuleCat.{u} R)
    (e : A ⊗[R] M ≃ₗ[A] (Fin r → A)) : Projective R r := by
  haveI : Module.FinitePresentation A (A ⊗[R] M) := Module.FinitePresentation.of_equiv e.symm
  haveI : Module.Free A (A ⊗[R] M) := Module.Free.of_equiv e.symm
  haveI : Module.FinitePresentation R M :=
    Langlands.CommutativeAlgebra.finitePresentation_of_finitePresentation_tensorProduct A
  haveI : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M A
  refine { M := M, projective := Module.Flat.projective_of_finitePresentation, rank := ?_ }
  intro p
  obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := A) p
  let := q.nontrivial
  rw [← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_of_equiv e]
  simp [Module.rankAtStalk_eq_finrank_of_free]

section Frames

variable {U V : CommRingCat.{u}} {P : Projective R r} {f : R ⟶ U}

/-- Coordinates of the scalar extension of an element in the given frame. -/
private def coord (b : Frame P f) (m : P.M) : Fin r → U :=
  letI := f.hom.toAlgebra
  b.symm ((1 : U) ⊗ₜ[R] m)

private lemma frame_ext (b c : Frame P f) (h : ∀ m : P.M, coord b m = coord c m) : b = c := by
  have he : b.symm.toModuleIso.hom = c.symm.toModuleIso.hom :=
    ModuleCat.ExtendScalars.hom_ext (f := f.hom) (M := P.M) h
  have hs : b.symm = c.symm := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom he)
  exact congrArg LinearEquiv.symm hs

private lemma coord_restrict (g : U ⟶ V) (b : Frame P f) (m : P.M) :
    coord (restrict g b) m = fun i => g.hom (coord b m i) := by
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  change TensorProduct.piScalarRight U V V (Fin r)
    (((ModuleCat.extendScalars g.hom).map b.toModuleIso.inv)
      ((ModuleCat.extendScalarsComp f.hom g.hom).hom.app P.M ((1 : V) ⊗ₜ[R] m))) = _
  rw [ModuleCat.extendScalarsComp_hom_app_one_tmul]
  change TensorProduct.piScalarRight U V V (Fin r) ((1 : V) ⊗ₜ[U] coord b m) = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  funext i
  exact (mul_one (g.hom (coord b m i)))

private lemma coord_cast {f' : R ⟶ U} (h : f = f') (b : Frame P f) (m : P.M) :
    coord (f := f') (h ▸ b) m = coord b m := by
  subst f'
  rfl

private lemma coord_restrictAlg (g : S ⟶ T) (b : Frame P (test S)) (m : P.M) :
    coord (restrictAlg g b) m = vec g (coord b m) := by
  unfold restrictAlg
  rw [coord_cast, coord_restrict]
  rfl

private lemma exists_frame (f : R ⟶ U) [i : Algebra R U] (hi : i = f.hom.toAlgebra)
    (e : U ⊗[R] P.M ≃ₗ[U] (Fin r → U)) :
    ∃ b : Frame P f, ∀ m : P.M, coord b m = e ((1 : U) ⊗ₜ[R] m) := by
  subst i
  exact ⟨e.symm, fun _ => rfl⟩

end Frames

private lemma coord_act {P : Projective R r} (C : Cocycle A r) (x y : A ⟶ S)
    (b : Frame P (test S)) (m : P.M) :
    coord (act (C.matrix x y) b) m = move C x y (coord b m) := by
  unfold act
  rw [map_inv]
  rfl

private def solutionOf {P : Projective R r} (C : Cocycle A r) (b : Frame P (test A))
    (h : ∀ {S : CommAlgCat.{u} R} (x y : A ⟶ S) (m : P.M),
      vec y (coord b m) = move C x y (vec x (coord b m))) : Solution C P where
  frame x := restrictAlg x b
  natural g x := by
    apply frame_ext
    intro m
    rw [coord_restrictAlg, coord_restrictAlg, coord_restrictAlg, vec_comp]
  transition x y := by
    apply frame_ext
    intro m
    rw [coord_act, coord_restrictAlg, coord_restrictAlg]
    exact h x y m

end Descent

open Descent in
/-- Effective descent of a GL cocycle over an arbitrary faithfully flat algebra. -/
theorem cocycleDescent : CocycleDescentStatement.{u} := by
  intro R r A hA C
  have h : (algebraMap R A).FaithfullyFlat := hA
  have := RingHom.faithfullyFlat_algebraMap_iff.mp h
  let K := LinearMap.ker (diff C)
  let e : A ⊗[R] K ≃ₗ[A] (Fin r → A) :=
    LinearEquiv.ofBijective (K.subtype.liftBaseChange A) (cover_bijective C)
  let P := projectiveOf (ModuleCat.of R K) e
  have ha : A.algebra = (test A).hom.toAlgebra := Algebra.algebra_ext _ _ fun _ => rfl
  obtain ⟨b, hb⟩ := exists_frame (P := P) (test A) ha e
  refine ⟨P, ⟨solutionOf C b ?_⟩⟩
  intro S x y m
  have hm : coord b m = K.subtype m :=
    (hb m).trans (LinearMap.liftBaseChange_one_tmul A K.subtype m)
  rw [hm]
  exact compatible C x y m

end Langlands.GroupScheme.GLFrame

import Langlands.Endoscopy.Generic.EvenFrame
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.LinearAlgebra.EpsilonHermitian.Witt

/-! # Extending a hyperbolic frame by Witt's theorem -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal EpsilonHermitianForm
open scoped _root_.Matrix
namespace EvenFrame
variable {F : Type} [Field F] {m : ℕ} {d : Fˣ}

/-- The left standard hyperbolic coordinate vector `e_i`. -/
abbrev left (F : Type) [Field F] (i : Fin m) : Space m F := Pi.single (.inl (some i)) 1

/-- The right standard hyperbolic coordinate vector `f_i`. -/
abbrev right (F : Type) [Field F] (i : Fin m) : Space m F := Pi.single (.inr (some i)) 1

/-- Pairing with `e_i` reads off the `f_i` coordinate. -/
theorem col_left (d : Fˣ) (x : Space m F) (i : Fin m) :
    form m d x (left F i) = x (.inr (some i)) := by
  change pairing m d x _ = _
  simp [pairing, left, Pi.single_apply]

/-- Pairing with `f_i` reads off the `e_i` coordinate. -/
theorem col_right (d : Fˣ) (x : Space m F) (i : Fin m) :
    form m d x (right F i) = x (.inl (some i)) := by
  change pairing m d x _ = _
  simp [pairing, right, Pi.single_apply]

/-- The form `EvenOrthogonal.form m d` is symmetric. -/
theorem symm (d : Fˣ) (x y : Space m F) : form m d x y = form m d y x := by
  have h := (form m d).conj_swap y x
  simpa [RingInvo.conj_id_apply] using h

private def col (u w : Fin m → Space m F) : Index m → Space m F
  | .inl (some i) => u i
  | .inr (some i) => w i
  | _ => 0

private theorem preserve (s : Set (Space m F)) (A : Space m F →ₗ[F] Space m F)
    (h : ∀ x ∈ s, ∀ y ∈ s, form m d (A x) (A y) = form m d x y) :
    ∀ x ∈ Submodule.span F s, ∀ y ∈ Submodule.span F s, form m d (A x) (A y) = form m d x y := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add _ _ _ _ ih ik => rw [map_add,map_add_right,map_add_right,ih,ik]
    | smul _ _ _ ih => rw [map_smul,map_smul_right,map_smul_right,ih]
  | zero => intros; simp
  | add _ _ _ _ ih ik =>
    intro y hy
    rw [map_add,map_add_left,map_add_left,ih y hy,ik y hy]
  | smul _ _ _ ih =>
    intro y hy
    rw [map_smul,map_smul_left,map_smul_left,ih y hy]

variable [CharZero F]

private theorem adjust (g : full m d) : ∃ q : full m d, (matrix q).det = 1 ∧
    (∀ i, q.val (left F i) = g.val (left F i)) ∧ ∀ i, q.val (right F i) = g.val (right F i) := by
  rcases det_eq_one_or_neg_one g with h|h
  · exact ⟨g,(matrix_det g).trans h,fun _ => rfl,fun _ => rfl⟩
  refine ⟨g * epsilon m d,?_,?_,?_⟩
  · rw [matrix_det,map_mul,det_epsilon,Units.val_mul,h]
    simp
  · intro i
    change g.val (reflect m F (left F i)) = _
    congr 1
    ext j
    by_cases hj : j = .inr none <;> simp [reflect,hj,left]
  · intro i
    change g.val (reflect m F (right F i)) = _
    congr 1
    ext j
    by_cases hj : j = .inr none <;> simp [reflect,hj,right]

end EvenFrame
open EvenFrame

theorem evenFrame : EvenFrameStatement := by
  intro F _ _ m d u w hu hw huw
  let A := (Matrix.of fun i j => col u w j i).mulVecLin
  have hl (i : Fin m) : A (left F i) = u i := by
    ext j
    simp [A,left,col]
  have hr (i : Fin m) : A (right F i) = w i := by
    ext j
    simp [A,right,col]
  let s := Set.range (left (m := m) F) ∪ Set.range (right (m := m) F)
  let U := Submodule.span F s
  have hp : ∀ x ∈ U, ∀ y ∈ U, form m d (A x) (A y) = form m d x y := by
    apply preserve
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · rw [hl,hl,hu,col_left]; simp [left]
    · rw [hl,hr,huw,col_right]; simp [left,Pi.single_apply,eq_comm]
    · rw [hr,hl,EvenFrame.symm d (w i),huw,col_left]; simp [right,Pi.single_apply]
    · rw [hr,hr,hw,col_right]; simp [right]
  have hs (x : Space m F) (hx : x ∈ U) (k : Index m) (hk : k = .inl none ∨ k = .inr none) :
      x k = 0 := by
    change x ∈ Submodule.span F s at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hk with rfl|rfl <;> simp [left,right]
    | zero => rfl
    | add _ _ _ _ ih ik => simp [ih,ik]
    | smul _ _ _ ih => simp [ih]
  have he (i : Fin m) : left F i ∈ U := Submodule.subset_span (.inl ⟨i,rfl⟩)
  have hf (i : Fin m) : right F i ∈ U := Submodule.subset_span (.inr ⟨i,rfl⟩)
  have hi : Function.Injective (A.domRestrict U) := by
    intro x y h
    change A x.val = A y.val at h
    apply Subtype.ext
    ext k
    rcases k with (_|i)|(_|i)
    · rw [hs _ x.property _ (.inl rfl),hs _ y.property _ (.inl rfl)]
    · rw [← col_right d x.val i, ← col_right d y.val i, ← hp _ x.property _ (hf i),
        ← hp _ y.property _ (hf i), h]
    · rw [hs _ x.property _ (.inr rfl),hs _ y.property _ (.inr rfl)]
    · rw [← col_left d x.val i, ← col_left d y.val i, ← hp _ x.property _ (he i),
        ← hp _ y.property _ (he i), h]
  obtain ⟨g,hg⟩ := exists_isometry_extend_of_injective (form_nondegenerate (d := d) (m := m))
    U (A.domRestrict U) hi (fun x y => hp _ x.property _ y.property)
  obtain ⟨q,hq,hql,hqr⟩ := adjust g
  have hunit : IsUnit (matrix q) := Matrix.isUnit_iff_isUnit_det _ |>.mpr (by rw [hq]; exact isUnit_one)
  refine ⟨⟨hunit.unit,MatrixModel.Comparison.gram_preserved q,hq⟩,?_,?_⟩
  · intro i
    change matrix q *ᵥ left F i = u i
    rw [matrix,LinearMap.toMatrix'_mulVec]
    exact (hql i).trans ((hg ⟨_,he i⟩).trans (hl i))
  · intro i
    change matrix q *ᵥ right F i = w i
    rw [matrix,LinearMap.toMatrix'_mulVec]
    exact (hqr i).trans ((hg ⟨_,hf i⟩).trans (hr i))

end Langlands.Endoscopy.Generic

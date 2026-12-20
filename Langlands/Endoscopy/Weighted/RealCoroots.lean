import Langlands.Endoscopy.Weighted.StandardLocal
import Langlands.Endoscopy.Weighted.CorootImages
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! # Real cocharacters and the orthogonal complement of a fixed flat -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Submodule
open scoped TensorProduct RealInnerProductSpace

variable {D : BasedDatum} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}

namespace InvariantFrame

/-- The perfect pairing in real coordinates, with the rational scalar extension retained. -/
def cocharacterEquiv (e : V ≃ₗ[ℝ] RealCocharacters D) : ℝ ⊗[ℚ] D.YQ ≃ₗ[ℝ] V :=
  let f : D.YQ ≃ₗ[ℚ] Module.Dual ℚ D.XQ :=
    (D.datum.flip.toPerfPair.baseChange ℤ ℚ _ _).trans
      (TensorProduct.isBaseChange ℤ D.X ℚ).toDualBaseChange
  (f.baseChange ℚ ℝ _ _).trans <|
    (TensorProduct.isBaseChange ℚ D.XQ ℝ).toDualBaseChange.trans <|
    (LinearMap.liftBaseChangeEquiv ℝ).symm.trans e.symm

variable (e : V ≃ₗ[ℝ] RealCocharacters D)

def vector : D.Y →ₗ[ℤ] V :=
  ((cocharacterEquiv e).toLinearMap.restrictScalars ℤ).comp
    (((TensorProduct.mk ℚ ℝ D.YQ 1).restrictScalars ℤ).comp (ratMap D.Y))

theorem eval_vector (y : D.Y) (x : D.X) :
    e (vector e y) (ratMap D.X x) = (D.datum.toLinearMap x y : ℝ) := by
  let f := (D.datum.flip.toPerfPair.baseChange ℤ ℚ _ _).trans
    (TensorProduct.isBaseChange ℤ D.X ℚ).toDualBaseChange
  let g := (TensorProduct.isBaseChange ℚ D.XQ ℝ).toDualBaseChange
  change e (e.symm ((LinearMap.liftBaseChangeEquiv ℝ).symm
    (g (1 ⊗ₜ[ℚ] f (ratMap D.Y y))))) _ = _
  rw [LinearEquiv.apply_symm_apply]
  change g (1 ⊗ₜ[ℚ] f (ratMap D.Y y)) (1 ⊗ₜ[ℚ] ratMap D.X x) = _
  refine ((TensorProduct.isBaseChange ℚ D.XQ ℝ).toDualBaseChange_tmul 1 (f (ratMap D.Y y))
    (ratMap D.X x)).trans ?_
  rw [one_mul]
  change algebraMap ℚ ℝ ((TensorProduct.isBaseChange ℤ D.X ℚ).toDualBaseChange
    (1 ⊗ₜ[ℤ] D.datum.flip.toPerfPair y) (1 ⊗ₜ[ℤ] x)) = _
  refine (congrArg (algebraMap ℚ ℝ)
    ((TensorProduct.isBaseChange ℤ D.X ℚ).toDualBaseChange_tmul 1
      (D.datum.flip.toPerfPair y) x)).trans ?_
  rw [one_mul]
  change algebraMap ℚ ℝ (algebraMap ℤ ℚ (D.datum.toLinearMap x y)) = _
  simp

private theorem ext_rat {f g : RealCocharacters D} (h : ∀ x, f (ratMap D.X x) = g (ratMap D.X x)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul,
      ← TensorProduct.smul_tmul', map_smul, map_smul]
    exact congrArg (a • ·) (h x)
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private theorem vector_total (v : V) (h : ∀ y, ⟪vector e y, v⟫ = 0) : v = 0 := by
  have H (x : D.YQ) : ⟪cocharacterEquiv e (1 ⊗ₜ[ℚ] x), v⟫ = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul q y =>
      rw [← mul_one q, ← smul_eq_mul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul,
        Rat.smul_def, mul_one]
      change ⟪cocharacterEquiv e ((q : ℝ) ⊗ₜ[ℚ] ratMap D.Y y), v⟫ = 0
      rw [← mul_one (q : ℝ), ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, real_inner_smul_left]
      exact mul_eq_zero_of_right _ (h y)
    | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, inner_add_left, hx, hy, add_zero]
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  suffices ∀ w, ⟪w, v⟫ = 0 from this v
  intro w
  obtain ⟨z, rfl⟩ := (cocharacterEquiv e).surjective w
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, real_inner_smul_left,
      H, mul_zero]
  | add _ _ hx hy => rw [map_add, inner_add_left, hx, hy, add_zero]

private def action (a : D.datum.Aut) : V ≃ₗ[ℝ] V :=
  e.trans ((LinearEquiv.congrLeft ℝ ℝ (a.weightEquiv.baseChange ℤ ℚ _ _)).trans e.symm)

private theorem action_eval (a : D.datum.Aut) (v : V) (x : D.XQ) :
    e (action e a v) (a.weightEquiv.baseChange ℤ ℚ _ _ x) = e v x := by
  simp [action, LinearEquiv.congrLeft_apply]

private theorem action_vector (a : D.datum.Aut) (y : D.Y) :
    action e a (vector e y) = vector e (a.coweightEquiv.symm y) := by
  apply e.injective
  apply ext_rat
  intro x
  obtain ⟨x, rfl⟩ := a.weightEquiv.surjective x
  change e _ (a.weightEquiv.baseChange ℤ ℚ _ _ (ratMap D.X x)) = _
  rw [action_eval, eval_vector, eval_vector, a.toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply]

private theorem difference_iff (a : D.datum.Aut) (hn : ∀ v, ‖action e a v‖ = ‖v‖) (v : V) :
    (∀ y, ⟪vector e (y - a.coweightEquiv.symm y), v⟫ = 0) ↔
      ∀ x, e v (a.weightEquiv.baseChange ℤ ℚ _ _ x) = e v x := by
  let u : V ≃ₗᵢ[ℝ] V := ⟨action e a, hn⟩
  have hu (y) : ⟪vector e (y - a.coweightEquiv.symm y), v⟫ =
      ⟪vector e y, v - u.symm v⟫ := by
    rw [map_sub, ← action_vector, inner_sub_left, inner_sub_right]
    have h := u.inner_map_map (vector e y) (u.symm v)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact congrArg (⟪vector e y, v⟫ - ·) h
  simp_rw [hu]
  have hf : (∀ y, ⟪vector e y, v - u.symm v⟫ = 0) ↔ action e a v = v := by
    rw [show action e a v = u v from rfl, ← LinearIsometryEquiv.eq_symm_apply]
    constructor
    · intro h
      exact sub_eq_zero.mp (vector_total e _ h)
    · intro h y
      rw [sub_eq_zero.mpr h, inner_zero_right]
  rw [hf]
  constructor
  · intro h x
    simpa only [h] using action_eval e a v x
  · intro h
    apply e.injective
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (a.weightEquiv.baseChange ℤ ℚ _ _).surjective x
    rw [action_eval, h]

variable {e}

private theorem coroot_iff (he : InvariantFrame σ e) (i : D.I) (v : V) :
    ⟪vector e (D.datum.coroot i), v⟫ = 0 ↔ e v (ratMap D.X (D.datum.root i)) = 0 := by
  let a := RootPairing.Equiv.reflection D.datum i
  have hn : ∀ w, ‖action e a w‖ = ‖w‖ := by
    intro w
    unfold action a
    rw [RootPairing.Equiv.reflection_weightEquiv]
    exact he.weyl _ (Subgroup.subset_closure ⟨i, Set.mem_univ _, rfl⟩) w
  have hf := difference_iff e a hn v
  unfold a at hf
  rw [RootPairing.Equiv.reflection_weightEquiv, RootPairing.Equiv.reflection_coweightEquiv,
    show (D.datum.coreflection i).symm = D.datum.coreflection i from D.datum.coreflection_inv i] at hf
  constructor
  · intro h
    have hd : ∀ y, ⟪vector e (y - D.datum.coreflection i y), v⟫ = 0 := by
      intro y
      rw [RootPairing.coreflection_apply, sub_sub_cancel, map_smul, ← Int.cast_smul_eq_zsmul ℝ,
        real_inner_smul_left, h, mul_zero]
    have h' := hf.mp hd (ratMap D.X (D.datum.root i))
    change e v (ratMap D.X (D.datum.reflection i (D.datum.root i))) = _ at h'
    rw [RootPairing.reflection_apply_self, map_neg, map_neg] at h'
    linarith
  · intro h
    have hd : ∀ x, e v ((D.datum.reflection i).baseChange ℤ ℚ _ _ x) = e v x := by
      have hh : (e v).comp (D.datum.reflection i |>.baseChange ℤ ℚ _ _).toLinearMap = e v := by
        apply ext_rat
        intro x
        change e v (ratMap D.X (D.datum.reflection i x)) = _
        rw [RootPairing.reflection_apply, map_sub, map_smul, map_sub, map_zsmul, h,
          smul_zero, sub_zero]
      exact fun x => LinearMap.congr_fun hh x
    have h' := hf.mpr hd (D.datum.coroot i)
    rw [RootPairing.coreflection_apply_self, sub_neg_eq_add, map_add, inner_add_left] at h'
    linarith

private theorem relations_iff (he : InvariantFrame σ e) (S : Set D.I) (v : V) :
    (∀ y ∈ centerRelations D σ S, ⟪vector e y, v⟫ = 0) ↔ v ∈ fixedFlat e σ S := by
  have hd (γ : Γ) := difference_iff e (σ γ) (he.galois γ) v
  constructor
  · intro h
    constructor
    · rintro _ ⟨i, hi, rfl⟩
      exact (coroot_iff he i v).mp (h _ (mem_sup_right (subset_span ⟨i, hi, rfl⟩)))
    · intro γ
      exact (hd γ).mp fun y => h _ (mem_sup_left (subset_span ⟨γ, y, rfl⟩))
  · intro hv
    let K := ((ℝ ∙ v)ᗮ.restrictScalars ℤ).comap (vector e)
    have hK (y) : y ∈ K ↔ ⟪vector e y, v⟫ = 0 := mem_orthogonal_singleton_iff_inner_left
    have h : centerRelations D σ S ≤ K.toAddSubgroup := by
      apply show _ ≤ K from sup_le (span_le.mpr ?_) (span_le.mpr ?_)
      · rintro _ ⟨γ, y, rfl⟩
        exact (hK _).mpr ((hd γ).mpr (hv.2 γ) y)
      · rintro _ ⟨i, hi, rfl⟩
        exact (hK _).mpr ((coroot_iff he i v).mpr (hv.1 _ ⟨i, hi, rfl⟩))
    exact fun y hy => (hK y).mp (h hy)

/-- For an invariant metric, realifying all the integral center relations yields the
orthogonal complement of the fixed flat, for any root subset. -/
theorem relation_space [FiniteDimensional ℝ V] (he : InvariantFrame σ e) (S : Set D.I) :
    ((span ℚ (ratMap D.Y '' (centerRelations D σ S : Set D.Y))).baseChange ℝ).map
      (cocharacterEquiv e).toLinearMap = (fixedFlat e σ S)ᗮ := by
  rw [baseChange_span, map_span, Set.image_image, Set.image_image]
  change span ℝ (vector e '' (centerRelations D σ S : Set D.Y)) = _
  suffices (span ℝ (vector e '' (centerRelations D σ S : Set D.Y)))ᗮ = fixedFlat e σ S by
    rw [← this, orthogonal_orthogonal]
  ext v
  rw [← relations_iff he]
  constructor
  · intro h y hy
    exact h _ (subset_span ⟨y, hy, rfl⟩)
  · intro h
    have hs : span ℝ (vector e '' (centerRelations D σ S : Set D.Y)) ≤ (ℝ ∙ v)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      exact mem_orthogonal_singleton_iff_inner_left.mpr (h y hy)
    exact fun x hx => mem_orthogonal_singleton_iff_inner_left.mp (hs hx)

end InvariantFrame
end Langlands.Endoscopy.Weighted

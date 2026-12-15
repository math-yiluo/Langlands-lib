import Langlands.MathlibBase

/-!
# Products of functions and partial evaluations

For families of spaces `V k ⊆ (X k → ℂ)`, `productSpan V` is the span of the functions
`m ↦ ∏_k v_k(m_k)` with `v_k ∈ V k` on `∏_k X k`. If a function in `productSpan V` has all its
partial functions `x ↦ φ(m with m_i replaced by x)` in subspaces `W i`, it lies in
`productSpan W`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}

/-- The span of the functions `m ↦ ∏_k v_k(m_k)` on `∏_k X k` with `v_k ∈ V k`. -/
def productSpan (V : ∀ k, Submodule ℂ (X k → ℂ)) : Submodule ℂ ((∀ k, X k) → ℂ) :=
  Submodule.span ℂ {φ | ∃ v : ∀ k, X k → ℂ, (∀ k, v k ∈ V k) ∧ φ = fun m => ∏ k, v k (m k)}

private theorem prod_update (v : ∀ k, X k → ℂ) (m : ∀ k, X k) (i : ι) (x : X i) :
    (∏ k, v k (Function.update m i x k)) = v i x * ∏ k ∈ Finset.univ.erase i, v k (m k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Apply a linear map in the coordinate `i`: `(T φ)(m) = (q (x ↦ φ(m with m_i = x)))(m_i)`. -/
private def coordinateMap (i : ι) (q : (X i → ℂ) →ₗ[ℂ] (X i → ℂ)) :
    ((∀ k, X k) → ℂ) →ₗ[ℂ] ((∀ k, X k) → ℂ) where
  toFun φ m := q (fun x => φ (Function.update m i x)) (m i)
  map_add' φ ψ := by
    funext m
    change q ((fun x => φ (Function.update m i x)) + fun x => ψ (Function.update m i x)) (m i) = _
    rw [map_add]
    rfl
  map_smul' c φ := by
    funext m
    change q (c • fun x => φ (Function.update m i x)) (m i) = _
    rw [map_smul]
    rfl

private theorem coordinateMap_of_mem (i : ι) (q : (X i → ℂ) →ₗ[ℂ] (X i → ℂ))
    (W : Submodule ℂ (X i → ℂ)) (hq : ∀ w ∈ W, q w = w) (φ : (∀ k, X k) → ℂ)
    (hφ : ∀ m : ∀ k, X k, (fun x => φ (Function.update m i x)) ∈ W) :
    coordinateMap i q φ = φ := by
  funext m
  change q (fun x => φ (Function.update m i x)) (m i) = φ m
  rw [hq _ (hφ m)]
  show φ (Function.update m i (m i)) = φ m
  rw [Function.update_eq_self]

private theorem coordinateMap_product (i : ι) (q : (X i → ℂ) →ₗ[ℂ] (X i → ℂ))
    (v : ∀ k, X k → ℂ) :
    coordinateMap i q (fun m => ∏ k, v k (m k)) =
      fun m => ∏ k, Function.update v i (q (v i)) k (m k) := by
  funext m
  change q (fun x => ∏ k, v k (Function.update m i x k)) (m i) = _
  have h : (fun x => ∏ k, v k (Function.update m i x k)) =
      (∏ k ∈ Finset.univ.erase i, v k (m k)) • v i := by
    funext x
    rw [prod_update, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- The partial functions of a function in `productSpan V` in the coordinate `i` lie in `V i`. -/
theorem partial_mem_of_mem_productSpan (V : ∀ k, Submodule ℂ (X k → ℂ))
    (φ : (∀ k, X k) → ℂ) (hφ : φ ∈ productSpan V) (i : ι) (m : ∀ k, X k) :
    (fun x => φ (Function.update m i x)) ∈ V i := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨v, hv, rfl⟩ := hφ
    have h : (fun x => ∏ k, v k (Function.update m i x k)) =
        (∏ k ∈ Finset.univ.erase i, v k (m k)) • v i := by
      funext x
      rw [prod_update, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h]
    exact (V i).smul_mem _ (hv i)
  | zero => exact (V i).zero_mem
  | add φ ψ _ _ hφ hψ => exact (V i).add_mem hφ hψ
  | smul c φ _ hφ => exact (V i).smul_mem c hφ

/-- A function in `productSpan V` whose partial functions in every coordinate `i` lie in `W i`
lies in `productSpan W`. -/
theorem mem_productSpan_of_partial (V W : ∀ k, Submodule ℂ (X k → ℂ))
    (φ : (∀ k, X k) → ℂ) (hφ : φ ∈ productSpan V)
    (hpart : ∀ (i : ι) (m : ∀ k, X k), (fun x => φ (Function.update m i x)) ∈ W i) :
    φ ∈ productSpan W := by
  classical
  let VI : Finset ι → ∀ k, Submodule ℂ (X k → ℂ) := fun I k => if k ∈ I then W k else V k
  suffices h : ∀ I : Finset ι, φ ∈ productSpan (VI I) by
    have h' := h Finset.univ
    simpa [VI] using h'
  intro I
  induction I using Finset.induction_on with
  | empty => simpa [VI] using hφ
  | @insert i I hi ih =>
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (W i)
    let q : (X i → ℂ) →ₗ[ℂ] (X i → ℂ) :=
      (W i).subtype.comp (Submodule.linearProjOfIsCompl (W i) U hU)
    have hq : ∀ w ∈ W i, q w = w := fun w hw =>
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hU ⟨w, hw⟩)
    have hqW : ∀ w, q w ∈ W i := fun w => by simp [q]
    rw [← coordinateMap_of_mem i q (W i) hq φ (hpart i)]
    have hle : productSpan (VI I) ≤
        (productSpan (VI (insert i I))).comap (coordinateMap i q) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      change coordinateMap i q (fun m => ∏ k, v k (m k)) ∈ productSpan (VI (insert i I))
      rw [coordinateMap_product]
      refine Submodule.subset_span ⟨Function.update v i (q (v i)), fun k => ?_, rfl⟩
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, VI, Finset.mem_insert, true_or, ite_true]
        exact hqW _
      · rw [Function.update_of_ne hk]
        have := hv k
        simp only [VI, Finset.mem_insert, hk, false_or] at this ⊢
        exact this
    exact hle ih

end Langlands.NormalizedIntertwining.Archimedean

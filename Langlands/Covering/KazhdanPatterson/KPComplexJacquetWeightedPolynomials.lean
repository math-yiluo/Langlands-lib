import Langlands.MathlibBase

/-!
# Weighted polynomial functions in complex coordinates

Polynomial functions of `x : ι → ℂ` and its conjugate, filtered by a weight attached to each
coordinate, and matrices whose entries are such functions with weights growing along the
superdiagonals. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeightedPolynomial

variable {ι : Type*}

/-! ### Monomials and the weight filtration -/

/-- The coordinate function `x ↦ x e`, conjugated when the flag is `true`. -/
def coordFun (q : ι × Bool) : (ι → ℂ) → ℂ :=
  fun x => if q.2 then conj (x q.1) else x q.1

/-- The monomial attached to a list of (conjugated) coordinates. -/
def monoFun (l : List (ι × Bool)) : (ι → ℂ) → ℂ :=
  (l.map coordFun).prod

variable (ht : ι → ℕ)

/-- The weight of a monomial: the sum of the weights of its coordinates. -/
def monoWeight (l : List (ι × Bool)) : ℕ :=
  (l.map fun q => ht q.1).sum

/-- The functions of weight at most `W`: the span of the monomials of weight at most `W`. -/
def weightSpace (W : ℤ) : Submodule ℂ ((ι → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ l, (monoWeight ht l : ℤ) ≤ W ∧ f = monoFun l}

theorem monoFun_mem (l : List (ι × Bool)) {W : ℤ} (h : (monoWeight ht l : ℤ) ≤ W) :
    monoFun l ∈ weightSpace ht W :=
  Submodule.subset_span ⟨l, h, rfl⟩

theorem weightSpace_mono {W W' : ℤ} (h : W ≤ W') : weightSpace ht W ≤ weightSpace ht W' := by
  apply Submodule.span_mono
  rintro f ⟨l, hl, rfl⟩
  exact ⟨l, hl.trans h, rfl⟩

theorem one_mem_weightSpace {W : ℤ} (hW : 0 ≤ W) : (1 : (ι → ℂ) → ℂ) ∈ weightSpace ht W :=
  monoFun_mem ht [] (by simpa [monoWeight] using hW)

theorem const_mem_weightSpace (c : ℂ) {W : ℤ} (hW : 0 ≤ W) :
    (fun _ => c : (ι → ℂ) → ℂ) ∈ weightSpace ht W := by
  have h := (weightSpace ht W).smul_mem c (one_mem_weightSpace ht hW)
  convert h using 1
  funext x
  simp

theorem coordFun_mem (q : ι × Bool) {W : ℤ} (hW : (ht q.1 : ℤ) ≤ W) :
    coordFun q ∈ weightSpace ht W := by
  have h := monoFun_mem ht [q] (W := W) (by simpa [monoWeight] using hW)
  simpa [monoFun] using h

theorem eq_zero_of_mem_weightSpace {W : ℤ} (hW : W < 0) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ weightSpace ht W) : f = 0 := by
  have hempty : {f : (ι → ℂ) → ℂ | ∃ l, (monoWeight ht l : ℤ) ≤ W ∧ f = monoFun l} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro l hl
    exact absurd ((not_lt.mpr (Int.natCast_nonneg _)) (lt_of_le_of_lt hl hW)) not_false
  rw [weightSpace, hempty, Submodule.span_empty, Submodule.mem_bot] at hf
  exact hf

theorem monoFun_append (l l' : List (ι × Bool)) : monoFun (l ++ l') = monoFun l * monoFun l' := by
  simp [monoFun, List.map_append, List.prod_append]

theorem monoWeight_append (l l' : List (ι × Bool)) :
    monoWeight ht (l ++ l') = monoWeight ht l + monoWeight ht l' := by
  simp [monoWeight, List.map_append, List.sum_append]

theorem mul_mem_weightSpace {W W' : ℤ} {f g : (ι → ℂ) → ℂ} (hf : f ∈ weightSpace ht W)
    (hg : g ∈ weightSpace ht W') : f * g ∈ weightSpace ht (W + W') := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨l', hl', rfl⟩ := hg
      rw [← monoFun_append]
      apply monoFun_mem
      rw [monoWeight_append]
      push_cast
      linarith
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
    | smul c g _ h =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c h
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  | smul c f _ h =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c h

theorem pow_mem_weightSpace {W : ℤ} {f : (ι → ℂ) → ℂ} (hf : f ∈ weightSpace ht W) (hW : 0 ≤ W) :
    ∀ n : ℕ, f ^ n ∈ weightSpace ht (n * W)
  | 0 => by simpa using one_mem_weightSpace ht (le_refl 0)
  | n + 1 => by
    rw [pow_succ]
    have h := mul_mem_weightSpace ht (pow_mem_weightSpace hf hW n) hf
    convert h using 2
    push_cast
    ring

/-- The weight spaces exhaust the polynomial functions. -/
def polySpace : Submodule ℂ ((ι → ℂ) → ℂ) := ⨆ W : ℕ, weightSpace ht W

theorem mem_polySpace_of_mem {W : ℤ} {f : (ι → ℂ) → ℂ} (hf : f ∈ weightSpace ht W) :
    f ∈ polySpace ht := by
  apply Submodule.mem_iSup_of_mem W.toNat
  exact weightSpace_mono ht (Int.self_le_toNat W) hf

theorem exists_weight_of_mem_polySpace {f : (ι → ℂ) → ℂ} (hf : f ∈ polySpace ht) :
    ∃ W : ℕ, f ∈ weightSpace ht W := by
  have hdir : Directed (· ≤ ·) fun W : ℕ => weightSpace ht (W : ℤ) := by
    intro a b
    exact ⟨max a b, weightSpace_mono ht (by exact_mod_cast le_max_left a b),
      weightSpace_mono ht (by exact_mod_cast le_max_right a b)⟩
  rw [polySpace, Submodule.mem_iSup_of_directed _ hdir] at hf
  exact hf

/-! ### Conjugation -/

theorem conj_coordFun (q : ι × Bool) :
    (fun x => conj (coordFun q x)) = coordFun (q.1, !q.2) := by
  funext x
  rcases q with ⟨e, b⟩
  cases b <;> simp [coordFun]

theorem conj_monoFun (l : List (ι × Bool)) :
    (fun x => conj (monoFun l x)) = monoFun (l.map fun q => (q.1, !q.2)) := by
  induction l with
  | nil => funext x; simp [monoFun]
  | cons q l ih =>
    funext x
    have h := congrFun ih x
    simp only [monoFun, List.map_cons, List.prod_cons, Pi.mul_apply, map_mul] at h ⊢
    rw [h, ← conj_coordFun]

theorem conj_mem_weightSpace {W : ℤ} {f : (ι → ℂ) → ℂ} (hf : f ∈ weightSpace ht W) :
    (fun x => conj (f x)) ∈ weightSpace ht W := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    rw [conj_monoFun]
    apply monoFun_mem
    simpa [monoWeight, Function.comp_def] using hl
  | zero =>
    have h : (fun x => conj ((0 : (ι → ℂ) → ℂ) x)) = 0 := by funext x; simp
    rw [h]
    exact (weightSpace ht W).zero_mem
  | add f₁ f₂ _ _ h₁ h₂ =>
    have h : (fun x => conj ((f₁ + f₂) x)) = (fun x => conj (f₁ x)) + fun x => conj (f₂ x) := by
      funext x; simp
    rw [h]
    exact Submodule.add_mem _ h₁ h₂
  | smul c f _ h =>
    have := Submodule.smul_mem _ (conj c) h
    convert this using 1
    funext x
    simp

/-! ### Differentiability and derivatives along vector fields -/

variable [Fintype ι]

omit [Fintype ι] in
theorem hasFDerivAt_coordFun (q : ι × Bool) (x : ι → ℂ) :
    HasFDerivAt (coordFun q)
      (if q.2 then (Complex.conjCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.proj q.1 : (ι → ℂ) →L[ℂ] ℂ).restrictScalars ℝ))
        else (ContinuousLinearMap.proj q.1 : (ι → ℂ) →L[ℂ] ℂ).restrictScalars ℝ) x := by
  unfold coordFun
  cases q.2 with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ((ContinuousLinearMap.proj q.1 : (ι → ℂ) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
  | true =>
    simp only [ite_true]
    exact (Complex.conjCLE.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj q.1 : (ι → ℂ) →L[ℂ] ℂ).restrictScalars ℝ)).hasFDerivAt

omit [Fintype ι] in
theorem differentiable_coordFun (q : ι × Bool) : Differentiable ℝ (coordFun q) :=
  fun x => (hasFDerivAt_coordFun q x).differentiableAt

omit [Fintype ι] in
theorem fderiv_coordFun_apply (q : ι × Bool) (x v : ι → ℂ) :
    fderiv ℝ (coordFun q) x v = coordFun q v := by
  rw [(hasFDerivAt_coordFun q x).fderiv]
  unfold coordFun
  cases q.2 <;> simp

theorem differentiable_monoFun (l : List (ι × Bool)) : Differentiable ℝ (monoFun l) := by
  induction l with
  | nil =>
    have h : monoFun ([] : List (ι × Bool)) = fun _ => 1 := by funext x; simp [monoFun]
    rw [h]
    exact differentiable_const _
  | cons q l ih =>
    have : monoFun (q :: l) = coordFun q * monoFun l := by simp [monoFun]
    rw [this]
    exact (differentiable_coordFun q).mul ih

theorem differentiable_of_mem_weightSpace {W : ℤ} {f : (ι → ℂ) → ℂ} (hf : f ∈ weightSpace ht W) :
    Differentiable ℝ f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, -, rfl⟩ := hf
    exact differentiable_monoFun l
  | zero => exact differentiable_const 0
  | add f₁ f₂ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c f _ h => exact h.const_smul c

theorem differentiable_of_mem_polySpace {f : (ι → ℂ) → ℂ} (hf : f ∈ polySpace ht) :
    Differentiable ℝ f := by
  obtain ⟨W, hW⟩ := exists_weight_of_mem_polySpace ht hf
  exact differentiable_of_mem_weightSpace ht hW

/-- The derivative of `f` along the vector field `V`. -/
def fieldDeriv (V : (ι → ℂ) → (ι → ℂ)) (f : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  fun x => fderiv ℝ f x (V x)

theorem fieldDeriv_add (V : (ι → ℂ) → (ι → ℂ)) {f g : (ι → ℂ) → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : fieldDeriv V (f + g) = fieldDeriv V f + fieldDeriv V g := by
  funext x
  simp [fieldDeriv, fderiv_add (hf x) (hg x)]

theorem fieldDeriv_smul (V : (ι → ℂ) → (ι → ℂ)) (c : ℂ) {f : (ι → ℂ) → ℂ}
    (hf : Differentiable ℝ f) : fieldDeriv V (c • f) = c • fieldDeriv V f := by
  funext x
  simp [fieldDeriv, fderiv_const_smul (hf x) c]

theorem fieldDeriv_mul (V : (ι → ℂ) → (ι → ℂ)) {f g : (ι → ℂ) → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) :
    fieldDeriv V (f * g) = fieldDeriv V f * g + f * fieldDeriv V g := by
  funext x
  have h := (hf x).hasFDerivAt.mul (hg x).hasFDerivAt
  simp only [fieldDeriv, Pi.mul_apply, Pi.add_apply]
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem fieldDeriv_mem_weightSpace (V : (ι → ℂ) → (ι → ℂ)) (δ : ℤ)
    (hV : ∀ e, (fun x => V x e) ∈ weightSpace ht (ht e + δ)) {W : ℤ} {f : (ι → ℂ) → ℂ}
    (hf : f ∈ weightSpace ht W) : fieldDeriv V f ∈ weightSpace ht (W + δ) := by
  have hcoord : ∀ q : ι × Bool, fieldDeriv V (coordFun q) ∈ weightSpace ht (ht q.1 + δ) := by
    intro q
    have h : fieldDeriv V (coordFun q) = fun x => if q.2 then conj (V x q.1) else V x q.1 := by
      funext x
      rw [fieldDeriv, fderiv_coordFun_apply]
      rfl
    rw [h]
    cases q.2 with
    | false => simpa using hV q.1
    | true => simpa using conj_mem_weightSpace ht (hV q.1)
  have hmono : ∀ l : List (ι × Bool),
      fieldDeriv V (monoFun l) ∈ weightSpace ht (monoWeight ht l + δ) := by
    intro l
    induction l with
    | nil =>
      have h : fieldDeriv V (monoFun ([] : List (ι × Bool))) = 0 := by
        funext x
        simp [fieldDeriv, monoFun]
      rw [h]
      exact Submodule.zero_mem _
    | cons q l ih =>
      have hm : monoFun (q :: l) = coordFun q * monoFun l := by simp [monoFun]
      rw [hm, fieldDeriv_mul V (differentiable_coordFun q) (differentiable_monoFun l)]
      have hw : (monoWeight ht (q :: l) : ℤ) + δ = (ht q.1 + δ) + monoWeight ht l := by
        simp [monoWeight]
        ring
      have hw' : (monoWeight ht (q :: l) : ℤ) + δ = ht q.1 + (monoWeight ht l + δ) := by
        simp [monoWeight]
        ring
      apply Submodule.add_mem
      · rw [hw]
        exact mul_mem_weightSpace ht (hcoord q) (monoFun_mem ht l le_rfl)
      · rw [hw']
        exact mul_mem_weightSpace ht (coordFun_mem ht q le_rfl) ih
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    exact weightSpace_mono ht (by linarith) (hmono l)
  | zero =>
    have h : fieldDeriv V (0 : (ι → ℂ) → ℂ) = 0 := by
      funext x
      simp [fieldDeriv]
    rw [h]
    exact Submodule.zero_mem _
  | add f₁ f₂ h₁ h₂ i₁ i₂ =>
    rw [fieldDeriv_add V (differentiable_of_mem_weightSpace ht h₁)
      (differentiable_of_mem_weightSpace ht h₂)]
    exact Submodule.add_mem _ i₁ i₂
  | smul c f h i =>
    rw [fieldDeriv_smul V c (differentiable_of_mem_weightSpace ht h)]
    exact Submodule.smul_mem _ c i

end Langlands.KazhdanPatterson.WeightedPolynomial

import Langlands.Representation.Archimedean.KoszulKostantIdentity

/-!
# Weight projections of forms

For a family `f` on a finite-dimensional complex inner product space, `wtProj f ν` is the
orthogonal projection onto the weight space of `ν`, and `formProj f μ` projects a function of
index pairs onto its component of weight `μ` for `formOp f`. It acts by
`(formProj f μ g) y = wtProj f (μ + ⟨y⟩) (g y)` and preserves alternating and block-supported
functions. If `f` satisfies `IsGLFamily f` and `IsUnitaryFamily f`, these projections commute
with `kostantOp A (formOp f)` (`IsGLFamily.commute_formProj_kostantOp`). For a regular weight
family the nonzero components have weights in `formBox l r`, and their sum is the function
(`IsRegularWeightFamily.sum_formProj`).
-/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset Function

/-! ## Roots and tuple weights -/

section Roots

variable {n r : ℕ}

theorem rootVec_self (k : Fin n) : rootVec k k = 0 := by
  simp [rootVec]

theorem rootVec_swap (i j : Fin n) : rootVec j i = -rootVec i j := by
  simp only [rootVec]
  abel

theorem rootVec_sub_rootVec_left (a i j : Fin n) : rootVec a j - rootVec a i = rootVec i j := by
  simp only [rootVec]
  abel

theorem rootVec_sub_rootVec_right (i j b : Fin n) : rootVec i b - rootVec j b = rootVec i j := by
  simp only [rootVec]
  abel

theorem rootVec_ne_zero {i j : Fin n} (h : i ≠ j) : rootVec i j ≠ 0 := by
  intro h0
  have := congrFun h0 i
  simp [rootVec, h] at this

theorem tupleWeight_eq_sum (y : Fin r → Fin n × Fin n) :
    tupleWeight y = ∑ m, rootVec (y m).1 (y m).2 := by
  funext i
  rw [tupleWeight, Finset.sum_apply, card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp only [rootVec, Pi.sub_apply, Pi.single_apply]
  simp only [@eq_comm _ i]

theorem tupleWeight_comp_perm (y : Fin r → Fin n × Fin n) (π : Equiv.Perm (Fin r)) :
    tupleWeight (y ∘ π) = tupleWeight y := by
  rw [tupleWeight_eq_sum, tupleWeight_eq_sum]
  exact Equiv.sum_comp π (fun m => rootVec (y m).1 (y m).2)

theorem tupleWeight_update (y : Fin r → Fin n × Fin n) (m : Fin r) (a b : Fin n) :
    tupleWeight (update y m (a, b)) = tupleWeight y - rootVec (y m).1 (y m).2 + rootVec a b := by
  rw [tupleWeight_eq_sum, tupleWeight_eq_sum, ← add_sum_erase _ _ (mem_univ m),
    ← add_sum_erase _ _ (mem_univ m), update_self]
  have : ∑ k ∈ univ.erase m, rootVec (update y m (a, b) k).1 (update y m (a, b) k).2 =
      ∑ k ∈ univ.erase m, rootVec (y k).1 (y k).2 :=
    sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  rw [this]
  abel

theorem tupleWeight_bounds (y : Fin r → Fin n × Fin n) (k : Fin n) :
    -(r : ℤ) ≤ tupleWeight y k ∧ tupleWeight y k ≤ r := by
  have h1 : #{l | (y l).1 = k} ≤ r := (card_filter_le _ _).trans (by simp)
  have h2 : #{l | (y l).2 = k} ≤ r := (card_filter_le _ _).trans (by simp)
  rw [tupleWeight]
  constructor <;> omega

/-- The weights of the entries of a tuple of pairs `(a, b)`, `a ∈ A`, `b ∉ A`, add up to `r`
over `A`. -/
theorem sum_tupleWeight_of_forall (A : Finset (Fin n)) (y : Fin r → Fin n × Fin n)
    (hy : ∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A) : ∑ i ∈ A, tupleWeight y i = r := by
  rw [sum_tupleWeight, filter_true_of_mem fun l _ => (hy l).1,
    filter_false_of_mem fun l _ => (hy l).2]
  simp

end Roots

/-! ## Slot operators and submodules -/

section SlotMem

variable {n : ℕ} {X : Type*} [AddCommGroup X]

theorem slotOp_congr {i j : Fin n} {φ ψ : Fin n × Fin n → X} {β : Fin n × Fin n}
    (h1 : β.2 = i → φ (β.1, j) = ψ (β.1, j)) (h2 : β.1 = j → φ (i, β.2) = ψ (i, β.2)) :
    slotOp i j φ β = slotOp i j ψ β := by
  unfold slotOp
  congr 1
  · split_ifs with h
    · exact h1 h
    · rfl
  · split_ifs with h
    · exact h2 h
    · rfl

theorem slotOp_mem {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) (i j : Fin n)
    {φ : Fin n × Fin n → V} (hφ : ∀ α, φ α ∈ S) (β : Fin n × Fin n) : slotOp i j φ β ∈ S := by
  unfold slotOp
  refine S.sub_mem ?_ ?_
  · split_ifs
    · exact hφ _
    · exact S.zero_mem
  · split_ifs
    · exact hφ _
    · exact S.zero_mem

end SlotMem

/-! ## Weight projections -/

section Projection

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {f : Fin n → Fin n → Module.End ℂ W}

/-- The orthogonal projection onto the weight space of `ν`. -/
def wtProj (f : Fin n → Fin n → Module.End ℂ W) (ν : Fin n → ℤ) : Module.End ℂ W :=
  ((wt f ν).starProjection : W →L[ℂ] W)

theorem wtProj_apply (ν : Fin n → ℤ) (v : W) : wtProj f ν v = (wt f ν).starProjection v := rfl

theorem wtProj_mem (ν : Fin n → ℤ) (v : W) : wtProj f ν v ∈ wt f ν :=
  (wt f ν).starProjection_apply_mem v

theorem wtProj_eq_self {ν : Fin n → ℤ} {v : W} (hv : v ∈ wt f ν) : wtProj f ν v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

theorem IsUnitaryFamily.wtProj_eq_zero (hu : IsUnitaryFamily f) {ν ν' : Fin n → ℤ} (h : ν' ≠ ν)
    {v : W} (hv : v ∈ wt f ν') : wtProj f ν v = 0 := by
  rw [wtProj_apply, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro w hw
  exact hu.inner_eq_zero_of_mem_wt (Ne.symm h) hw hv

/-- The matrix units of a unitary `𝔤𝔩_n` family move the weight projections along their roots. -/
theorem IsGLFamily.apply_wtProj (he : IsGLFamily f) (hu : IsUnitaryFamily f) (ν : Fin n → ℤ)
    (i j : Fin n) (v : W) : f i j (wtProj f ν v) = wtProj f (ν + rootVec i j) (f i j v) := by
  symm
  rw [wtProj_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (he.apply_mem_wt (wtProj_mem ν v) i j) fun w hw => ?_
  rw [← (f i j).map_sub, hu i j]
  have hw' : f j i w ∈ wt f ν := by
    have := he.apply_mem_wt hw j i
    rwa [add_assoc, rootVec_swap i j, add_neg_cancel, add_zero] at this
  exact Submodule.starProjection_inner_eq_zero v _ hw'

/-- For a unitary family with `wtDom f l = ⊤`, a vector is the sum of its weight projections
over any finite set containing the weights of all nonzero weight vectors. -/
theorem sum_wtProj (hu : IsUnitaryFamily f) {l : Fin n → ℤ} (htop : wtDom f l = ⊤)
    (T : Finset (Fin n → ℤ)) (hT : ∀ (ν : Fin n → ℤ) (x : W), x ∈ wt f ν → x ≠ 0 → ν ∈ T)
    (v : W) : ∑ ν ∈ T, wtProj f ν v = v := by
  have hV : OrthogonalFamily ℂ (fun ν : T => wt f (ν : Fin n → ℤ))
      fun ν => (wt f (ν : Fin n → ℤ)).subtypeₗᵢ := by
    rw [orthogonalFamily_iff_pairwise]
    intro ν ν' hνν'
    rw [Function.onFun, Submodule.isOrtho_iff_inner_eq]
    intro u hu' w hw
    exact hu.inner_eq_zero_of_mem_wt (fun h => hνν' (Subtype.ext h)) hu' hw
  have hmem : v ∈ iSup fun ν : T => wt f (ν : Fin n → ℤ) := by
    have hv : v ∈ wtDom f l := by
      rw [htop]
      trivial
    refine (iSup₂_le fun ν _ => ?_ : wtDom f l ≤ _) hv
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    · exact (le_iSup (fun ν : T => wt f (ν : Fin n → ℤ)) ⟨ν, hT ν x hx hx0⟩) hx
  rw [← sum_coe_sort T]
  exact hV.sum_projection_of_mem_iSup v hmem

end Projection

/-! ## Weight projections of forms -/

section FormProjection

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {f : Fin n → Fin n → Module.End ℂ W}

/-- The weight projection of forms for `Δ`: `(Π_μ g)(y) = P_{μ + ⟨y⟩}(g y)`. -/
def formProj (f : Fin n → Fin n → Module.End ℂ W) (μ : Fin n → ℤ) :
    Module.End ℂ ((Fin r → Fin n × Fin n) → W) where
  toFun g y := wtProj f (μ + tupleWeight y) (g y)
  map_add' g h := by
    funext y
    simp only [Pi.add_apply, map_add]
  map_smul' c g := by
    funext y
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

theorem formProj_apply (μ : Fin n → ℤ) (g : (Fin r → Fin n × Fin n) → W)
    (y : Fin r → Fin n × Fin n) : formProj f μ g y = wtProj f (μ + tupleWeight y) (g y) := rfl

theorem formProj_mem_wt (μ : Fin n → ℤ) (g : (Fin r → Fin n × Fin n) → W) :
    formProj f μ g ∈ wt (fun i j => formOp f i j) μ :=
  mem_wt_formOp_iff.mpr fun _ => wtProj_mem _ _

theorem IsAltForm.formProj {g : (Fin r → Fin n × Fin n) → W} (hg : IsAltForm g)
    (μ : Fin n → ℤ) : IsAltForm (formProj f μ g) := by
  intro π y
  rw [formProj_apply, formProj_apply, tupleWeight_comp_perm, hg π y, map_zsmul]

theorem IsBlockSupported.formProj {A : Finset (Fin n)} {g : (Fin r → Fin n × Fin n) → W}
    (hg : IsBlockSupported A g) (μ : Fin n → ℤ) : IsBlockSupported A (formProj f μ g) := by
  intro y m hm
  rw [formProj_apply, hg y m hm, map_zero]

/-- `Π_{μ + α} Δ_{ij} = Δ_{ij} Π_μ` for the root `α = e_i - e_j`. -/
theorem IsGLFamily.formProj_formOp (he : IsGLFamily f) (hu : IsUnitaryFamily f)
    {μ ν : Fin n → ℤ} (i j : Fin n) (hν : ν = μ + rootVec i j)
    (g : (Fin r → Fin n × Fin n) → W) :
    formProj f ν (formOp f i j g) = formOp f i j (formProj f μ g) := by
  subst hν
  funext y
  rw [formProj_apply, formOp_apply, formOp_apply, map_add, map_sum, formProj_apply,
    he.apply_wtProj hu]
  congr 1
  · rw [add_right_comm]
  · refine sum_congr rfl fun m _ => ?_
    refine Eq.trans (slotOp_map (wtProj f (μ + rootVec i j + tupleWeight y)).toAddMonoidHom i j _ _).symm ?_
    refine slotOp_congr (fun h => ?_) (fun h => ?_)
    · have hw : μ + tupleWeight (update y m ((y m).1, j)) = μ + rootVec i j + tupleWeight y := by
        rw [tupleWeight_update, h, ← rootVec_sub_rootVec_left (y m).1 i j]
        abel
      simp only [LinearMap.toAddMonoidHom_coe, formProj_apply, hw]
    · have hw : μ + tupleWeight (update y m (i, (y m).2)) = μ + rootVec i j + tupleWeight y := by
        rw [tupleWeight_update, h, ← rootVec_sub_rootVec_right i j (y m).2]
        abel
      simp only [LinearMap.toAddMonoidHom_coe, formProj_apply, hw]

theorem IsGLFamily.formProj_mul_formOp (he : IsGLFamily f) (hu : IsUnitaryFamily f)
    {μ ν : Fin n → ℤ} (i j : Fin n) (hν : ν = μ + rootVec i j) :
    formProj (r := r) f ν * formOp f i j = formOp f i j * formProj f μ :=
  LinearMap.ext fun g => he.formProj_formOp hu i j hν g

theorem IsGLFamily.commute_formProj_formOp_self (he : IsGLFamily f) (hu : IsUnitaryFamily f)
    (μ : Fin n → ℤ) (k : Fin n) :
    Commute (formProj (r := r) f μ) (formOp f k k) :=
  he.formProj_mul_formOp hu k k (by rw [rootVec_self, add_zero])

theorem IsGLFamily.commute_formProj_formOp_mul (he : IsGLFamily f) (hu : IsUnitaryFamily f)
    (μ : Fin n → ℤ) (i j : Fin n) :
    Commute (formProj (r := r) f μ) (formOp f i j * formOp f j i) := by
  have h1 := he.formProj_mul_formOp (r := r) hu (μ := μ - rootVec i j) (ν := μ) i j
    (sub_add_cancel μ _).symm
  have h2 := he.formProj_mul_formOp (r := r) hu (μ := μ) (ν := μ - rootVec i j) j i
    (by rw [rootVec_swap i j, sub_eq_add_neg])
  show formProj f μ * (formOp f i j * formOp f j i) = formOp f i j * formOp f j i * formProj f μ
  rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]

/-- For a unitary `𝔤𝔩_n` family, the weight projections of forms commute with `kostantOp A Δ`. -/
theorem IsGLFamily.commute_formProj_kostantOp (he : IsGLFamily f) (hu : IsUnitaryFamily f)
    (μ : Fin n → ℤ) (A : Finset (Fin n)) :
    Commute (formProj (r := r) f μ) (kostantOp A fun i j => formOp f i j) := by
  simp only [kostantOp, blockCasimir, crossTrace]
  refine Commute.add_right (Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_)
    (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_)
  · split_ifs
    · exact he.commute_formProj_formOp_mul hu μ i j
    · exact Commute.zero_right _
  · split_ifs
    · exact (he.commute_formProj_formOp_self hu μ a).sub_right
        (he.commute_formProj_formOp_self hu μ b)
    · exact Commute.zero_right _

end FormProjection

/-! ## The box of weights -/

section Box

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {f : Fin n → Fin n → Module.End ℂ W} {l : Fin n → ℤ}

/-- The weights `μ` with `|μ_k| ≤ 2 ∑ |l_j| + r`. -/
def formBox (l : Fin n → ℤ) (r : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(2 * ∑ j, |l j| + r)) (2 * ∑ j, |l j| + r)

/-- If `x ≠ 0` has weight `ν`, then `ν - ⟨y⟩` lies in `formBox l r` for every tuple `y` of
`r` index pairs. -/
theorem IsRegularWeightFamily.sub_tupleWeight_mem_formBox (hf : IsRegularWeightFamily f l)
    {ν : Fin n → ℤ} {x : W} (hx : x ∈ wt f ν) (hx0 : x ≠ 0) (y : Fin r → Fin n × Fin n) :
    ν - tupleWeight y ∈ formBox l r := by
  have hm := isMajorizedBy_of_mem_wt hf.gl hf.unitary hf.wtDom_eq_top hx hx0
  have hM : 0 ≤ ∑ j, |l j| := sum_nonneg fun j _ => abs_nonneg (l j)
  refine Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr ?_
  have h1 := hm.le_sum_abs k
  have h2 := hm.neg_le k
  have h3 := tupleWeight_bounds y k
  simp only [Pi.sub_apply]
  constructor <;> linarith [h3.1, h3.2]

theorem IsRegularWeightFamily.mem_formBox_of_apply_ne_zero (hf : IsRegularWeightFamily f l)
    {μ : Fin n → ℤ} {g : (Fin r → Fin n × Fin n) → W} (hg : g ∈ wt (fun i j => formOp f i j) μ)
    {y : Fin r → Fin n × Fin n} (hy : g y ≠ 0) : μ ∈ formBox l r := by
  have := hf.sub_tupleWeight_mem_formBox (mem_wt_formOp_iff.mp hg y) hy y
  rwa [add_sub_cancel_right] at this

/-- **Weight decomposition of forms.** -/
theorem IsRegularWeightFamily.sum_formProj (hf : IsRegularWeightFamily f l)
    (g : (Fin r → Fin n × Fin n) → W) : ∑ μ ∈ formBox l r, formProj f μ g = g := by
  funext y
  rw [Finset.sum_apply]
  simp only [formProj_apply]
  have hinj : Set.InjOn (fun μ => μ + tupleWeight y) (formBox l r : Set (Fin n → ℤ)) := by
    intro a _ b _ h
    exact add_right_cancel h
  rw [← sum_image (f := fun ν => wtProj f ν (g y)) hinj]
  refine sum_wtProj hf.unitary hf.wtDom_eq_top _ (fun ν x hx hx0 => ?_) (g y)
  exact mem_image.mpr ⟨ν - tupleWeight y, hf.sub_tupleWeight_mem_formBox hx hx0 y,
    sub_add_cancel _ _⟩

end Box

end Langlands.Archimedean

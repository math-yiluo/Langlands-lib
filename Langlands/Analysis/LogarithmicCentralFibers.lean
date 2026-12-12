import Langlands.Analysis.HolomorphicExponentialPolynomialReconstruction

/-! # Splitting logarithmic series by a finite set of central frequencies -/

noncomputable section

open Set MvPolynomial
open scoped Classical

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι κ : Type*}

variable [Fintype ι] [Fintype κ] in
theorem logarithmicExponentEvaluation_sumElim (c : ι → ℂ) (η : κ → ℂ) (x : ι ⊕ κ → ℝ) :
    logarithmicExponentEvaluation (Sum.elim c η) x =
      logarithmicExponentEvaluation c (x ∘ Sum.inl) + logarithmicExponentEvaluation η (x ∘ Sum.inr) := by
  simp only [logarithmicExponentEvaluation, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

/-- Identify a fiber of the central weight inside a fixed active fiber with the
fiber of the joint weight. -/
def jointLogarithmicFrequencyFiberEquiv {T : Type*} (weight : T → ι ⊕ κ → ℂ)
    (c : ι → ℂ) (η : κ → ℂ) :
    {t : {t : T // weight t ∘ Sum.inr = η} // weight t.val ∘ Sum.inl = c} ≃
      {t : T // weight t = Sum.elim c η} :=
    { toFun := fun t => ⟨t.val.val, funext fun i => by
        cases i with
        | inl i => exact congrFun t.property i
        | inr i => exact congrFun t.val.property i⟩
      invFun := fun t => ⟨⟨t.val, funext fun j => congrFun t.property (Sum.inr j)⟩,
        funext fun i => congrFun t.property (Sum.inl i)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

/-- Split a sum over an active frequency into the sums over joint frequencies.
Only the finitely many central frequencies in `B` contribute. -/
theorem eq_sum_jointFrequencyFiber {T : Type*}
    (weight : T → ι ⊕ κ → ℂ) (B : Finset (ι → ℂ)) (f : T → ℂ)
    (hB : ∀ t, weight t ∘ Sum.inl ∉ B → f t = 0)
    (η : κ → ℂ) (z : ℂ) (g : (ι ⊕ κ → ℂ) → ℂ)
    (hs : HasSum (fun t : {t // weight t ∘ Sum.inr = η} => f t.val) z)
    (hg : ∀ θ, HasSum (fun t : {t // weight t = θ} => f t.val) (g θ)) :
    z = ∑ c ∈ B, g (Sum.elim c η) := by
  let A := {t : T // weight t ∘ Sum.inr = η}
  let central (t : A) := weight t.val ∘ Sum.inl
  have hsum (c : ι → ℂ) :
      HasSum (fun t : {t : A // central t = c} => f t.val.val) (g (Sum.elim c η)) :=
    (jointLogarithmicFrequencyFiberEquiv weight c η).hasSum_iff.mpr (hg (Sum.elim c η))
  have h := hs.tsum_fiberwise central
  have he (c : ι → ℂ) : (∑' t : {t : A // central t = c}, f t.val.val) =
      g (Sum.elim c η) := (hsum c).tsum_eq
  change HasSum (fun c => ∑' t : {t : A // central t = c}, f t.val.val) z at h
  simp_rw [he] at h
  refine h.tsum_eq.symm.trans (tsum_eq_sum (s := B) ?_)
  intro c hc
  refine (hsum c).unique ?_
  have hz (t : {t : A // central t = c}) : f t.val.val = 0 :=
    hB _ fun ht => hc (t.property ▸ ht)
  simpa only [hz] using (hasSum_zero : HasSum (fun _ : {t : A // central t = c} => (0 : ℂ)) 0)

variable [Fintype ι] [Fintype κ] in
/-- In the finite reconstruction, adjoining the active exponential to every
central term recovers the partially grouped logarithmic term. -/
theorem logarithmicPolynomialTerm_sumElim (p : MvPolynomial (ι ⊕ κ) ℂ)
    (c : ι → ℂ) (η : κ → ℂ) (x : ι ⊕ κ → ℝ) :
    logarithmicPolynomialTerm p (Sum.elim c η) x =
      logarithmicPolynomialTerm p (Sum.elim c 0) x *
        Complex.exp (logarithmicExponentEvaluation η (x ∘ Sum.inr)) := by
  simp [logarithmicPolynomialTerm, logarithmicExponentEvaluation, Complex.exp_add, mul_assoc]

variable [Fintype κ]

/-- In a direction with nonpositive real coordinates, a finite integer-shift
cover bounds the modulus of all the exponential factors uniformly. -/
theorem HasLogarithmicExponentShiftCover.exists_exp_norm_le
    {K : Set (κ → ℂ)} (hK : HasLogarithmicExponentShiftCover K) (y : κ → ℝ)
    (hy : ∀ i, y i ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ K, ‖Complex.exp (logarithmicExponentEvaluation η y)‖ ≤ C := by
  obtain ⟨B, hB⟩ := hK
  let b (μ : κ → ℂ) := ‖Complex.exp (logarithmicExponentEvaluation μ y)‖
  refine ⟨∑ μ ∈ B, b μ, Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro η hη
  obtain ⟨μ, hμ, n, rfl⟩ := hB η hη
  refine le_trans ?_ (Finset.single_le_sum (f := b) (fun _ _ => norm_nonneg _) hμ)
  simp only [b, Complex.norm_exp, Real.exp_le_exp, logarithmicExponentEvaluation, LinearMap.coe_mk,
    AddHom.coe_mk, add_mul, Finset.sum_add_distrib, Complex.add_re, add_le_iff_nonpos_right,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.natCast_re]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hy i)

variable [Fintype ι] {J X : Type*} [Fintype J] {n : ℕ}

/-- Splitting a logarithmic series by a finite set of central frequencies
preserves absolute convergence deeper than the active coordinates of the
interpolation nodes. -/
theorem summable_norm_logarithmicPolynomialReconstruction
    (c : J → ι → ℂ) (a : Fin n → ι ⊕ κ → ℝ) (b : Fin n → J → MvPolynomial (ι ⊕ κ) ℂ)
    (F : (κ → ℂ) → (ι ⊕ κ → ℝ) → X → ℂ) (z : X)
    (hcover : HasLogarithmicExponentShiftCover {η | ∃ t, F η (a t) z ≠ 0})
    (habs : ∀ t, Summable (fun η => ‖F η (a t) z *
      Complex.exp (logarithmicExponentEvaluation η (a t ∘ Sum.inr))‖))
    (x : ι ⊕ κ → ℝ) (hx : ∀ t i, x (Sum.inr i) ≤ a t (Sum.inr i)) :
    Summable (fun l : J × (κ → ℂ) => ‖logarithmicPolynomialTerm
      (logarithmicPolynomialReconstruction a b (F l.2) l.1 z) (Sum.elim (c l.1) l.2) x‖) := by
  let y (t : Fin n) : κ → ℝ := x ∘ Sum.inr - a t ∘ Sum.inr
  choose C hC hbound using fun t =>
    hcover.exists_exp_norm_le (y t) (fun i => sub_nonpos.mpr (hx t i))
  let term (j : J) (η : κ → ℂ) :=
    logarithmicPolynomialTerm (logarithmicPolynomialReconstruction a b (F η) j z) (Sum.elim (c j) η) x
  refine (summable_prod_of_nonneg (f := fun l : J × (κ → ℂ) => ‖term l.1 l.2‖)
    (fun l => norm_nonneg (term l.1 l.2))).2 ⟨fun j => ?_, (hasSum_fintype _).summable⟩
  let v : ι ⊕ κ → ℂ := fun i => (x i : ℂ)
  let g (t : Fin n) (η : κ → ℂ) :=
    F η (a t) z * Complex.exp (logarithmicExponentEvaluation η (a t ∘ Sum.inr))
  let K (j : J) (t : Fin n) :=
    eval v (b t j) * Complex.exp (logarithmicExponentEvaluation (c j) (x ∘ Sum.inl))
  have hg (t : Fin n) : Summable (fun η => ‖g t η‖) := habs t
  have hsum : Summable (fun η => ∑ t, ‖g t η‖ * (‖K j t‖ * C t)) :=
    summable_sum fun t _ => (hg t).mul_right _
  apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro η
  have he : term j η = ∑ t, g t η * (K j t * Complex.exp (logarithmicExponentEvaluation η (y t))) := by
    simp only [term, logarithmicPolynomialTerm, logarithmicPolynomialReconstruction, smul_eq_C_mul,
      map_sum, map_mul, eval_C, logarithmicExponentEvaluation_sumElim, Complex.exp_add,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    have hexp : Complex.exp (logarithmicExponentEvaluation η (x ∘ Sum.inr)) =
        Complex.exp (logarithmicExponentEvaluation η (a t ∘ Sum.inr)) *
          Complex.exp (logarithmicExponentEvaluation η (y t)) := by
      rw [← Complex.exp_add, ← map_add]
      congr 2
      simp [y, add_sub_cancel]
    simp only [g, K, v]
    rw [hexp]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  by_cases ht : F η (a t) z = 0
  · simp [g, ht]
  · simp only [norm_mul]
    gcongr
    exact hbound t η ⟨t, ht⟩

end Langlands.Analysis

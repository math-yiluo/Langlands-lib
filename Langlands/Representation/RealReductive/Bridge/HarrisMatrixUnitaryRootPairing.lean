import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryCompactCartan
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # The root pairing of the diagonal compact Cartan subalgebra of `U(n - 1, 1)`

For `R₀ = (clozelNoncompactUnitary n).zeroReductive _` and its diagonal compact Cartan subalgebra
`𝔱`, the trace form is `-κ Σ_j s_j t_j` on `diag(i s)` and `diag(i t)` for a constant `κ`,
and `κ > 0` when `0 < n`. For `0 < n`, the coroot vector of the diagonal form of `w ∈ ℂⁿ` is
`diag(i Re w / κ)` and the root pairing is `⟨w', w⟩ = Σ_j Re w'_j Re w_j / κ`. The roots pairing
positively with the diagonal form of `w` are the `e_a - e_b` with `Re w_b < Re w_a`; they form a
positive system when `j ↦ Re w_j` is injective, since `diag(i Re w)` is then a regular element of
`𝔱`. The half sums of roots are diagonal forms.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

local notation "𝕄" => Unit → Matrix (Fin n) (Fin n) ℂ
local notation "R₀" => (clozelNoncompactUnitary n).zeroReductive
  (clozelNoncompactUnitary_isInnerType n)
local notation "𝔱" => harrisDiagonalCartan n
local notation "𝔨" => harrisUnitaryCompactLie n Unit ()

/-! ## The trace form on `𝔱` -/

/-- The real-linear functional `M ↦ Tr_ℝ(L_M)` on `𝕄`, so that `traceForm X Y` is its value
at `X Y`. -/
def harrisTraceLinear : 𝕄 →ₗ[ℝ] ℝ :=
  LinearMap.trace ℝ 𝕄 ∘ₗ LinearMap.mul ℝ 𝕄

theorem harrisTraceLinear_apply (M : 𝕄) :
    harrisTraceLinear n M = LinearMap.trace ℝ 𝕄 (LinearMap.mulLeft ℝ M) :=
  rfl

theorem traceForm_eq_harrisTraceLinear (X Y : 𝕄) : traceForm X Y = harrisTraceLinear n (X * Y) :=
  rfl

/-- The matrix unit `E_ab` of `𝕄`. -/
abbrev harrisMatrixUnit (a b : Fin n) : 𝕄 :=
  fun _ => Matrix.single a b 1

/-- All diagonal matrix units have the same trace: `E_aa = E_ab E_ba` and `E_bb = E_ba E_ab`. -/
theorem harrisTraceLinear_unit_eq (a b : Fin n) :
    harrisTraceLinear n (harrisMatrixUnit n a a) = harrisTraceLinear n (harrisMatrixUnit n b b) := by
  have h1 : harrisMatrixUnit n a a = harrisMatrixUnit n a b * harrisMatrixUnit n b a := by
    funext u
    change Matrix.single a a (1 : ℂ) = Matrix.single a b (1 : ℂ) * Matrix.single b a (1 : ℂ)
    rw [Matrix.single_mul_single_same, mul_one]
  have h2 : harrisMatrixUnit n b b = harrisMatrixUnit n b a * harrisMatrixUnit n a b := by
    funext u
    change Matrix.single b b (1 : ℂ) = Matrix.single b a (1 : ℂ) * Matrix.single a b (1 : ℂ)
    rw [Matrix.single_mul_single_same, mul_one]
  rw [h1, h2, harrisTraceLinear_apply, harrisTraceLinear_apply, LinearMap.mulLeft_mul,
    LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    LinearMap.trace_mul_comm]

/-- **The trace constant** `κ = Tr_ℝ(L_1) / n`; it is the trace of every diagonal matrix
unit. -/
def harrisTraceConstant : ℝ :=
  harrisTraceLinear n 1 / n

local notation "κ" => harrisTraceConstant n

theorem harrisTraceLinear_unit (a : Fin n) : harrisTraceLinear n (harrisMatrixUnit n a a) = κ := by
  have hsum : ∑ b : Fin n, harrisMatrixUnit n b b = 1 := by
    funext u
    rw [Finset.sum_apply]
    exact Matrix.sum_single_one
  have h : harrisTraceLinear n 1 = n * harrisTraceLinear n (harrisMatrixUnit n a a) := by
    rw [← hsum, map_sum, Finset.sum_congr rfl fun b _ => harrisTraceLinear_unit_eq n b a,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  rw [harrisTraceConstant, h, mul_div_cancel_left₀ _ hn]

theorem harrisTraceConstant_pos (hn : 0 < n) : 0 < κ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : harrisTraceLinear n 1 = Module.finrank ℝ 𝕄 := by
    rw [harrisTraceLinear_apply, LinearMap.mulLeft_one, ← Module.End.one_eq_id,
      LinearMap.trace_one]
  rw [harrisTraceConstant, h1]
  exact div_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr hn)

/-- The trace of a real diagonal matrix `diag(r)` is `κ Σ_j r_j`. -/
theorem harrisTraceLinear_diagonal (r : Fin n → ℝ) :
    harrisTraceLinear n (fun _ => Matrix.diagonal fun j => (r j : ℂ)) = κ * ∑ j, r j := by
  have h : (fun _ : Unit => Matrix.diagonal fun j => (r j : ℂ)) =
      ∑ j, r j • harrisMatrixUnit n j j := by
    funext u
    rw [Finset.sum_apply, ← Matrix.sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, Matrix.smul_single, Complex.real_smul, mul_one]
  rw [h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, harrisTraceLinear_unit, smul_eq_mul, mul_comm]

/-- **The trace form on `𝔱`**: `traceForm (diag(i s)) (diag(i t)) = -κ Σ_j s_j t_j`. -/
theorem traceForm_harrisDiagonalElement (s t : Fin n → ℝ) :
    traceForm (((harrisDiagonalElement n s : 𝔱) : (R₀).lieAlgebra) : 𝕄)
      (((harrisDiagonalElement n t : 𝔱) : (R₀).lieAlgebra) : 𝕄) =
      -(κ * ∑ j, s j * t j) := by
  rw [traceForm_eq_harrisTraceLinear]
  have h : (((harrisDiagonalElement n s : 𝔱) : (R₀).lieAlgebra) : 𝕄) *
      (((harrisDiagonalElement n t : 𝔱) : (R₀).lieAlgebra) : 𝕄) =
      fun _ => Matrix.diagonal fun j => ((-(s j * t j) : ℝ) : ℂ) := by
    funext u
    change Matrix.diagonal (fun a => Complex.I * s a) * Matrix.diagonal (fun a => Complex.I * t a) =
      _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    push_cast
    linear_combination ((s j : ℂ) * t j) * Complex.I_sq
  rw [h, harrisTraceLinear_diagonal, Finset.sum_neg_distrib, mul_neg]

/-! ## Coroot vectors and the pairing -/

/-- The element `diag(i Re w / κ)` of `𝔱`, the coroot vector of the diagonal form of `w`. -/
def harrisCorootVector (w : Fin n → ℂ) : 𝔱 :=
  harrisDiagonalElement n fun j => (w j).re / κ

theorem isCorootVector_harrisDiagonalForm (hn : 0 < n) (w : Fin n → ℂ) :
    (R₀).IsCorootVector 𝔱 (harrisDiagonalForm n w) (harrisCorootVector n w) := by
  intro X
  rw [← harrisDiagonalElement_im n X, harrisCorootVector, traceForm_harrisDiagonalElement,
    harrisDiagonalForm_element, neg_neg, Complex.im_sum, Finset.mul_sum]
  have hκ := (harrisTraceConstant_pos n hn).ne'
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  field_simp
  ring

/-- Coroot vectors of diagonal forms are unique, since `-traceForm` is positive definite on
`𝔱`. -/
theorem eq_harrisCorootVector_of_isCorootVector (hn : 0 < n) {w : Fin n → ℂ} {H : 𝔱}
    (hH : (R₀).IsCorootVector 𝔱 (harrisDiagonalForm n w) H) : H = harrisCorootVector n w := by
  have hκ := (harrisTraceConstant_pos n hn).ne'
  rw [← harrisDiagonalElement_im n H] at hH ⊢
  have h0 := isCorootVector_harrisDiagonalForm n hn w
  have key : ∀ t : Fin n → ℝ, ∑ j, (harrisDiagonalMatrix n H j j).im * t j =
      ∑ j, (w j).re / κ * t j := by
    intro t
    have e1 := hH (harrisDiagonalElement n t)
    have e2 := h0 (harrisDiagonalElement n t)
    rw [traceForm_harrisDiagonalElement] at e1
    rw [harrisCorootVector, traceForm_harrisDiagonalElement] at e2
    have e := e1.trans e2.symm
    rw [neg_neg, neg_neg] at e
    exact mul_left_cancel₀ hκ e
  rw [harrisCorootVector]
  congr 1
  funext j
  have := key (Pi.single j 1)
  simpa [Pi.single_apply] using this

/-- **The coroot vector of a diagonal form** is `diag(i Re w / κ)`. -/
theorem corootVector_harrisDiagonalForm (hn : 0 < n) (w : Fin n → ℂ) :
    (R₀).corootVector 𝔱 (harrisDiagonalForm n w) = harrisCorootVector n w :=
  eq_harrisCorootVector_of_isCorootVector n hn
    ((R₀).isCorootVector_corootVector 𝔱 ⟨_, isCorootVector_harrisDiagonalForm n hn w⟩)

/-- **The root pairing of diagonal forms**: `⟨w', w⟩ = Σ_j Re w'_j Re w_j / κ`. -/
theorem rootPairing_harrisDiagonalForm (hn : 0 < n) (w' w : Fin n → ℂ) :
    (R₀).rootPairing 𝔱 (harrisDiagonalForm n w') (harrisDiagonalForm n w) =
      (∑ j, (w' j).re * (w j).re) / κ := by
  rw [RealReductiveGroup.rootPairing, corootVector_harrisDiagonalForm n hn, harrisCorootVector,
    harrisDiagonalForm_element, Complex.im_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- `⟨w, e_a - e_b⟩ = (Re w_a - Re w_b) / κ`. -/
theorem rootPairing_harrisDiagonalRoot (w : Fin n → ℂ) (a b : Fin n) :
    (R₀).rootPairing 𝔱 (harrisDiagonalForm n w) (harrisDiagonalRoot n a b) =
      ((w a).re - (w b).re) / κ := by
  rw [harrisDiagonalRoot, rootPairing_harrisDiagonalForm n (Fin.pos a)]
  congr 1
  simp only [Pi.sub_apply, Complex.sub_re, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  simp [apply_ite Complex.re]

/-! ## Roots pairing positively, regularity and half sums -/

/-- **The roots pairing positively with the diagonal form of `w`** are the `e_a - e_b` with
`Re w_b < Re w_a`. They form a positive system when `j ↦ Re w_j` is injective. -/
theorem mem_positiveRootsOfForm_harrisDiagonalForm (w : Fin n → ℂ) (α : 𝔱 →ₗ[ℝ] ℂ) :
    α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) ↔
      ∃ a b, (w b).re < (w a).re ∧ α = harrisDiagonalRoot n a b := by
  constructor
  · rintro ⟨hα, hpos⟩
    obtain ⟨a, b, -, rfl⟩ := (isRoot_harrisDiagonalCartan_iff n α).mp hα
    rw [rootPairing_harrisDiagonalRoot] at hpos
    exact ⟨a, b, sub_pos.mp ((div_pos_iff_of_pos_right
      (harrisTraceConstant_pos n (Fin.pos a))).mp hpos), rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    have hne : a ≠ b := by
      rintro rfl
      exact lt_irrefl _ hab
    refine ⟨(isRoot_harrisDiagonalCartan_iff n _).mpr ⟨a, b, hne, rfl⟩, ?_⟩
    rw [rootPairing_harrisDiagonalRoot]
    exact div_pos (sub_pos.mpr hab) (harrisTraceConstant_pos n (Fin.pos a))

/-- A diagonal form is a regular parameter exactly when the real parts of its coefficients are
pairwise distinct. -/
theorem isRegularParameter_harrisDiagonalForm_iff (w : Fin n → ℂ) :
    (R₀).IsRegularParameter 𝔱 (harrisDiagonalForm n w) ↔
      Function.Injective fun j => (w j).re := by
  constructor
  · intro h a b hab
    by_contra hne
    apply h _ ((isRoot_harrisDiagonalCartan_iff n _).mpr ⟨a, b, hne, rfl⟩)
    rw [rootPairing_harrisDiagonalRoot]
    simp only at hab
    rw [hab, sub_self, zero_div]
  · intro h α hα
    obtain ⟨a, b, hab, rfl⟩ := (isRoot_harrisDiagonalCartan_iff n α).mp hα
    rw [rootPairing_harrisDiagonalRoot]
    exact div_ne_zero (sub_ne_zero.mpr fun he => hab (h he))
      (harrisTraceConstant_pos n (Fin.pos a)).ne'

/-- The forms `e_a - e_b` are distinct for distinct pairs with `a ≠ b`. -/
theorem injOn_harrisDiagonalRoot :
    Set.InjOn (fun p : Fin n × Fin n => harrisDiagonalRoot n p.1 p.2) {p | p.1 ≠ p.2} := by
  intro p hp q _ h
  obtain ⟨h1, h2⟩ := harrisDiagonalRoot_inj n hp h
  exact Prod.ext h1.symm h2.symm

/-- **Half sums of roots in coordinates**: for a finite set `S` of pairs `(a, b)` with
`a ≠ b`, `ρ` of the set of the roots `e_a - e_b`, `(a, b) ∈ S`, is the diagonal form of
`½ Σ_{(a, b) ∈ S} (e_a - e_b)`. -/
theorem rho_image_harrisDiagonalRoot (S : Finset (Fin n × Fin n)) (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    RealReductiveGroup.rho
        ((fun p : Fin n × Fin n => harrisDiagonalRoot n p.1 p.2) '' (S : Set (Fin n × Fin n))) =
      harrisDiagonalForm n ((2⁻¹ : ℂ) • ∑ p ∈ S, (Pi.single p.1 1 - Pi.single p.2 1)) := by
  rw [RealReductiveGroup.rho,
    finsum_mem_image ((injOn_harrisDiagonalRoot n).mono fun p hp => hS p hp),
    finsum_mem_coe_finset]
  simp only [harrisDiagonalRoot, map_smul, map_sum]

open Classical in
/-- The roots pairing positively with the diagonal form of `w`, as the image of a finite set of
pairs. -/
theorem positiveRootsOfForm_harrisDiagonalForm (w : Fin n → ℂ) :
    (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) =
      (fun p : Fin n × Fin n => harrisDiagonalRoot n p.1 p.2) ''
        ((Finset.univ.filter fun p : Fin n × Fin n => (w p.2).re < (w p.1).re :
          Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
  ext α
  rw [mem_positiveRootsOfForm_harrisDiagonalForm]
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab, rfl⟩

open Classical in
/-- The positive compact roots of the diagonal form of `w`, i.e. the compact roots pairing
positively with it: the `e_a - e_b` with `Re w_b < Re w_a` and `E_ab` in the compact Lie
algebra. -/
theorem compactPositiveRoots_harrisDiagonalForm (w : Fin n → ℂ) :
    {α ∈ (R₀).positiveRootsOfForm 𝔱 (harrisDiagonalForm n w) | (R₀).IsCompactRoot 𝔱 α} =
      (fun p : Fin n × Fin n => harrisDiagonalRoot n p.1 p.2) ''
        ((Finset.univ.filter fun p : Fin n × Fin n =>
          (w p.2).re < (w p.1).re ∧ harrisRootVector () p.1 p.2 ∈ 𝔨 :
          Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
  ext α
  simp only [Set.mem_ofPred_eq, mem_positiveRootsOfForm_harrisDiagonalForm, Set.mem_image,
    Finset.coe_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, hab, rfl⟩, hc⟩
    have hne : a ≠ b := by
      rintro rfl
      exact lt_irrefl _ hab
    exact ⟨a, b, ⟨hab, (isCompactRoot_harrisDiagonalRoot_iff n hne).mp hc⟩, rfl⟩
  · rintro ⟨a, b, ⟨hab, hc⟩, rfl⟩
    have hne : a ≠ b := by
      rintro rfl
      exact lt_irrefl _ hab
    exact ⟨⟨a, b, hab, rfl⟩, (isCompactRoot_harrisDiagonalRoot_iff n hne).mpr hc⟩

/-- `harrisDiagonalForm n` is injective: the value at `diag(i e_r)` is `i w_r`. -/
theorem harrisDiagonalForm_injective : Function.Injective (harrisDiagonalForm n) := by
  intro w w' h
  funext r
  have := LinearMap.congr_fun h (harrisDiagonalElement n (Pi.single r 1))
  simp only [harrisDiagonalForm_apply, harrisDiagonalMatrix_single, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  exact mul_right_cancel₀ Complex.I_ne_zero this

end Langlands.RealReductive

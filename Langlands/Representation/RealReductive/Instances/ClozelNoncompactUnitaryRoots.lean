import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryCartan
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # Roots of the diagonal compact Cartan subalgebra of `U(n - 1, 1)`

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Matrix
open scoped TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-! ## The forms `e_p - e_q` -/

/-- **The form `X ↦ X_pp - X_qq`** on `𝔱`; for `p ≠ q` these are the roots. -/
def rootForm (p q : Fin n) : clozelCartan n →ₗ[ℝ] ℂ :=
  cartanForm (Pi.single p 1 - Pi.single q 1)

theorem rootForm_apply (p q : Fin n) (X : clozelCartan n) :
    rootForm p q X =
      ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () p p -
        ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () q q := by
  simp [rootForm, cartanForm_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem rootForm_self (p : Fin n) : rootForm p p = 0 := by
  rw [rootForm, sub_self, cartanForm_zero]

theorem rootForm_ne_zero {p q : Fin n} (hpq : p ≠ q) : rootForm p q ≠ 0 := by
  intro h
  have := congrArg (fun f => f (clozelCartanElem (Pi.single p 1))) h
  simp only [rootForm, cartanForm_single, LinearMap.zero_apply, Pi.sub_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hpq, sub_zero, mul_one] at this
  exact Complex.I_ne_zero this

theorem rootForm_injOn :
    Set.InjOn (fun pq : Fin n × Fin n => rootForm pq.1 pq.2) {pq | pq.1 ≠ pq.2} := by
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' h
  simp only [Set.mem_ofPred_eq] at hpq hpq'
  have h' := cartanForm_injective h
  have h1 := congrFun h' p
  have h2 := congrFun h' q
  simp only [Pi.sub_apply, Pi.single_apply, ite_true, hpq, Ne.symm hpq, ite_false,
    sub_zero, zero_sub] at h1 h2
  have hp : p = p' := by
    by_contra hne
    simp only [hne, ite_false, zero_sub] at h1
    split_ifs at h1 <;> norm_num at h1
  have hq : q = q' := by
    by_contra hne
    simp only [hne, ite_false, sub_zero] at h2
    split_ifs at h2 <;> norm_num at h2
  rw [hp, hq]

/-! ## Root spaces -/

/-- The commutator of an element of `𝔱` with `B` multiplies the `(p, q)` entry of `B` by
`X_pp - X_qq`. -/
theorem clozelCartan_lie_apply (X : clozelCartan n) (B : 𝕄 n) (p q : Fin n) :
    ⁅((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n), B⁆ () p q = rootForm p q X * B () p q := by
  rw [LieRing.of_associative_ring_bracket]
  change (((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () * B () -
    B () * ((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) ()) p q = _
  rw [← (X.2 : (((X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) ()).IsDiag).diagonal_diag,
    diagonal_commutator_apply, rootForm_apply]
  rfl

/-- **Root spaces of `𝔱`**, read through `ℂ ⊗ 𝔤 ≅ M_n(ℂ)`: `Y` lies in the root space of `α` if
and only if `(X_pp - X_qq) Y_pq = α(X) Y_pq` for all `X ∈ 𝔱` and all `p, q`. -/
theorem mem_rootSpace_clozelCartan {α : clozelCartan n →ₗ[ℝ] ℂ}
    {Y : (clozelNoncompactZero n).complexLieAlgebra} :
    Y ∈ (clozelNoncompactZero n).rootSpace (clozelCartan n) α ↔
      ∀ (X : clozelCartan n) (p q : Fin n),
        rootForm p q X * clozelComplexLieEquiv n Y () p q =
          α X * clozelComplexLieEquiv n Y () p q := by
  rw [RealReductiveGroup.mem_rootSpace]
  constructor
  · intro h X p q
    have := congrArg (fun Z => clozelComplexLieEquiv n Z () p q) (h X)
    simp only [LieEquiv.map_lie, map_smul, clozelComplexLieEquiv_tmul, one_smul] at this
    rw [clozelCartan_lie_apply] at this
    exact this
  · intro h X
    have key : clozelComplexLieEquiv n
        ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : (clozelNoncompactZero n).lieAlgebra), Y⁆ =
          clozelComplexLieEquiv n (α X • Y) := by
      rw [LieEquiv.map_lie, map_smul, clozelComplexLieEquiv_tmul, one_smul]
      funext u p q
      cases u
      rw [clozelCartan_lie_apply, h X p q]
      rfl
    exact (clozelComplexLieEquiv n).injective key

/-- **The roots of `𝔱`** are the forms `X ↦ X_pp - X_qq` for `p ≠ q`. -/
theorem isRoot_clozelCartan_iff {α : clozelCartan n →ₗ[ℝ] ℂ} :
    (clozelNoncompactZero n).IsRoot (clozelCartan n) α ↔ ∃ p q, p ≠ q ∧ α = rootForm p q := by
  constructor
  · rintro ⟨hα, hne⟩
    obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hY' : clozelComplexLieEquiv n Y ≠ 0 := by
      exact fun h => hY0 ((clozelComplexLieEquiv n).injective (h.trans (map_zero _).symm))
    obtain ⟨p, q, hpq⟩ : ∃ p q, clozelComplexLieEquiv n Y () p q ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hY'
      funext u p q
      cases u
      exact hc p q
    have hαe : α = rootForm p q := by
      refine LinearMap.ext fun X => ?_
      exact (mul_right_cancel₀ hpq ((mem_rootSpace_clozelCartan.mp hY) X p q)).symm
    refine ⟨p, q, fun h => hα ?_, hαe⟩
    rw [hαe, h, rootForm_self]
  · rintro ⟨p, q, hpq, rfl⟩
    refine ⟨rootForm_ne_zero hpq, (Submodule.ne_bot_iff _).mpr
      ⟨(clozelComplexLieEquiv n).symm fun _ => Matrix.single p q 1, ?_, ?_⟩⟩
    · rw [mem_rootSpace_clozelCartan]
      intro X p' q'
      rw [LieEquiv.apply_symm_apply]
      by_cases h : p = p' ∧ q = q'
      · obtain ⟨rfl, rfl⟩ := h
        rfl
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ h, mul_zero, mul_zero]
    · intro h
      have := congrArg (fun Z => clozelComplexLieEquiv n Z () p q) h
      simp at this

/-! ## The trace form on `𝔱` -/

/-- The trace form of `Unit → M_n(ℂ)` is `2n · Re tr(X Y)`. -/
theorem traceForm_clozel (X Y : 𝕄 n) :
    traceForm X Y = 2 * n * (Matrix.trace (X () * Y ())).re := by
  rw [traceForm, trace_mulLeft_pi (B := fun _ : Unit => Matrix (Fin n) (Fin n) ℂ),
    Fintype.sum_unique, trace_mulLeft_matrix]
  rfl

/-- On `𝔱`, `B(diag(i s), diag(i t)) = -2n Σ_j s_j t_j`. -/
theorem traceForm_clozelDiag (s t : Fin n → ℝ) :
    traceForm (clozelDiag s) (clozelDiag t) = -(2 * n * ∑ j, s j * t j) := by
  rw [traceForm_clozel]
  simp only [clozelDiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]

/-! ## Coroots and the pairing -/

/-- `diag(i Re ν / 2n)` is a coroot vector of `cartanForm ν`. -/
theorem isCorootVector_cartanForm (ν : Fin n → ℂ) :
    (clozelNoncompactZero n).IsCorootVector (clozelCartan n) (cartanForm ν)
      (clozelCartanElem fun j => (ν j).re / (2 * n)) := by
  intro X
  obtain ⟨t, rfl⟩ : ∃ t, X = clozelCartanElem t := ⟨_, eq_clozelCartanElem X⟩
  rw [coe_clozelCartanElem, coe_clozelCartanElem, traceForm_clozelDiag,
    cartanForm_clozelCartanElem, neg_neg]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
  field_simp

/-- Coroot vectors in `𝔱` are unique. -/
theorem isCorootVector_clozelCartan_unique {α : clozelCartan n →ₗ[ℝ] ℂ} {H H' : clozelCartan n}
    (h : (clozelNoncompactZero n).IsCorootVector (clozelCartan n) α H)
    (h' : (clozelNoncompactZero n).IsCorootVector (clozelCartan n) α H') : H = H' := by
  obtain ⟨a, rfl⟩ : ∃ a, H = clozelCartanElem a := ⟨_, eq_clozelCartanElem H⟩
  obtain ⟨b, rfl⟩ : ∃ b, H' = clozelCartanElem b := ⟨_, eq_clozelCartanElem H'⟩
  congr 1
  funext j
  have e := (h (clozelCartanElem (Pi.single j 1))).trans (h' (clozelCartanElem (Pi.single j 1))).symm
  simp only [coe_clozelCartanElem, traceForm_clozelDiag, neg_neg] at e
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  have hn : (2 * n : ℝ) ≠ 0 := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
    positivity
  exact mul_left_cancel₀ hn e

/-- **The coroot vector of `cartanForm ν`** is `diag(i Re ν / 2n)`. -/
theorem corootVector_cartanForm (ν : Fin n → ℂ) :
    (clozelNoncompactZero n).corootVector (clozelCartan n) (cartanForm ν) =
      clozelCartanElem fun j => (ν j).re / (2 * n) :=
  isCorootVector_clozelCartan_unique
    ((clozelNoncompactZero n).isCorootVector_corootVector _ ⟨_, isCorootVector_cartanForm ν⟩)
    (isCorootVector_cartanForm ν)

/-- **The pairing** `⟨cartanForm μ, cartanForm ν⟩ = Σ_j Re μ_j Re ν_j / 2n`. -/
theorem rootPairing_cartanForm (μ ν : Fin n → ℂ) :
    (clozelNoncompactZero n).rootPairing (clozelCartan n) (cartanForm μ) (cartanForm ν) =
      (∑ j, (μ j).re * (ν j).re) / (2 * n) := by
  rw [RealReductiveGroup.rootPairing, corootVector_cartanForm, cartanForm_clozelCartanElem]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The pairing with the root `e_p - e_q` is `(Re μ_p - Re μ_q) / 2n`. -/
theorem rootPairing_rootForm (μ : Fin n → ℂ) (p q : Fin n) :
    (clozelNoncompactZero n).rootPairing (clozelCartan n) (cartanForm μ) (rootForm p q) =
      ((μ p).re - (μ q).re) / (2 * n) := by
  rw [rootForm, rootPairing_cartanForm]
  congr 1
  simp [Pi.single_apply, apply_ite Complex.re, mul_sub, Finset.sum_sub_distrib]

/-! ## Regular forms, positively pairing roots and their half-sum -/

/-- **`cartanForm μ` is regular** if and only if the real parts of the `μ_j` are distinct. -/
theorem isRegularParameter_cartanForm_iff (μ : Fin n → ℂ) :
    (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) (cartanForm μ) ↔
      ∀ p q, p ≠ q → (μ p).re ≠ (μ q).re := by
  constructor
  · intro h p q hpq heq
    apply h _ (isRoot_clozelCartan_iff.mpr ⟨p, q, hpq, rfl⟩)
    rw [rootPairing_rootForm, heq, sub_self, zero_div]
  · rintro h α hα
    obtain ⟨p, q, hpq, rfl⟩ := isRoot_clozelCartan_iff.mp hα
    rw [rootPairing_rootForm]
    have hn : (2 * n : ℝ) ≠ 0 := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos p).ne'
      positivity
    exact div_ne_zero (sub_ne_zero.mpr (h p q hpq)) hn

/-- **The roots pairing positively with `cartanForm μ`** are the `e_p - e_q` with
`Re μ_q < Re μ_p`. -/
theorem positiveRootsOfForm_cartanForm (μ : Fin n → ℂ) :
    (clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) (cartanForm μ) =
      (fun pq : Fin n × Fin n => rootForm pq.1 pq.2) '' {pq | (μ pq.2).re < (μ pq.1).re} := by
  ext α
  constructor
  · rintro ⟨hα, hpos⟩
    obtain ⟨p, q, hpq, rfl⟩ := isRoot_clozelCartan_iff.mp hα
    refine ⟨(p, q), ?_, rfl⟩
    rw [rootPairing_rootForm] at hpos
    have hn : (0 : ℝ) < 2 * n := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos p)
      positivity
    have := (div_pos_iff_of_pos_right hn).mp hpos
    simp only [Set.mem_ofPred_eq]
    linarith
  · rintro ⟨⟨p, q⟩, hlt, rfl⟩
    simp only [Set.mem_ofPred_eq] at hlt
    have hpq : p ≠ q := by
      rintro rfl
      exact lt_irrefl _ hlt
    refine ⟨isRoot_clozelCartan_iff.mpr ⟨p, q, hpq, rfl⟩, ?_⟩
    rw [rootPairing_rootForm]
    have hn : (0 : ℝ) < 2 * n := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos p)
      positivity
    exact div_pos (by linarith) hn

/-- The coefficients of the half-sum of the roots pairing positively with `cartanForm μ`:
`ρ_j = ½ (#{k | Re μ_k < Re μ_j} - #{k | Re μ_j < Re μ_k})`. -/
def rhoCoeff (μ : Fin n → ℂ) (j : Fin n) : ℂ :=
  (2⁻¹ : ℂ) * ((∑ k, if (μ k).re < (μ j).re then (1 : ℂ) else 0) -
    ∑ k, if (μ j).re < (μ k).re then (1 : ℂ) else 0)

/-- Counting the pairs `(p, q)` with `c p q` that have `j` as first or as second entry. -/
theorem sum_sum_ite_single (c : Fin n → Fin n → Prop) [DecidableRel c] (j : Fin n) :
    ∑ p, ∑ q, (if c p q then (Pi.single p (1 : ℂ) - Pi.single q 1 : Fin n → ℂ) j else 0) =
      (∑ k, if c j k then (1 : ℂ) else 0) - ∑ k, if c k j then (1 : ℂ) else 0 := by
  have e : ∀ p q, (if c p q then (Pi.single p (1 : ℂ) - Pi.single q 1 : Fin n → ℂ) j else 0) =
      (if c p q then (Pi.single p (1 : ℂ) : Fin n → ℂ) j else 0) -
        (if c p q then (Pi.single q (1 : ℂ) : Fin n → ℂ) j else 0) := by
    intro p q
    split_ifs <;> simp
  simp_rw [e, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro p _ hp
      simp [Pi.single_eq_of_ne (Ne.symm hp)]
    · simp
  · rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp
    · intro q _ hq
      simp [Pi.single_eq_of_ne (Ne.symm hq)]
    · simp

/-- `cartanForm` as an additive map. -/
def cartanFormHom : (Fin n → ℂ) →+ (clozelCartan n →ₗ[ℝ] ℂ) where
  toFun := cartanForm
  map_zero' := cartanForm_zero
  map_add' := cartanForm_add

theorem cartanForm_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℂ) :
    cartanForm (∑ i ∈ s, f i) = ∑ i ∈ s, cartanForm (f i) :=
  map_sum (cartanFormHom (n := n)) f s

/-- **The half-sum of the roots pairing positively with `cartanForm μ`** is
`cartanForm (rhoCoeff μ)`. -/
theorem rho_positiveRootsOfForm_cartanForm (μ : Fin n → ℂ) :
    RealReductiveGroup.rho
        ((clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) (cartanForm μ)) =
      cartanForm (rhoCoeff μ) := by
  have hP : {pq : Fin n × Fin n | (μ pq.2).re < (μ pq.1).re} =
      ((Finset.univ.filter fun pq : Fin n × Fin n => (μ pq.2).re < (μ pq.1).re :
        Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    ext pq
    simp
  have hinj : Set.InjOn (fun pq : Fin n × Fin n => rootForm pq.1 pq.2)
      {pq : Fin n × Fin n | (μ pq.2).re < (μ pq.1).re} := by
    refine rootForm_injOn.mono ?_
    intro pq hpq h
    change (μ pq.2).re < (μ pq.1).re at hpq
    rw [h] at hpq
    exact lt_irrefl _ hpq
  rw [RealReductiveGroup.rho, positiveRootsOfForm_cartanForm, finsum_mem_image hinj, hP,
    finsum_mem_coe_finset]
  have hsum : ∑ pq ∈ Finset.univ.filter (fun pq : Fin n × Fin n => (μ pq.2).re < (μ pq.1).re),
      rootForm pq.1 pq.2 =
      cartanForm (∑ pq ∈ Finset.univ.filter
        (fun pq : Fin n × Fin n => (μ pq.2).re < (μ pq.1).re),
        (Pi.single pq.1 1 - Pi.single pq.2 1 : Fin n → ℂ)) := by
    exact (cartanForm_sum _ fun pq : Fin n × Fin n => (Pi.single pq.1 1 - Pi.single pq.2 1 :
      Fin n → ℂ)).symm
  rw [hsum]
  refine (cartanForm_smul _ _).symm.trans (congrArg cartanForm (funext fun j => ?_))
  rw [Pi.smul_apply, smul_eq_mul, rhoCoeff, Finset.sum_apply, Finset.sum_filter,
    Fintype.sum_prod_type, sum_sum_ite_single (fun p q => (μ q).re < (μ p).re) j]

end Langlands.RealReductive

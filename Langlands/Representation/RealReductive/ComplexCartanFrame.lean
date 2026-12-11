import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Langlands.Representation.RealReductive.DiracInequalityStatement

/-!
# Orthonormal frames of the Cartan decomposition of `𝔤𝔩_n(ℂ)`

The real Lie algebra `𝔤₀ = 𝔤𝔩_n(ℂ)` has the Cartan decomposition `𝔤₀ = 𝔨₀ ⊕ 𝔭₀` into
skew-Hermitian matrices `𝔨₀ = 𝔲(n)` and Hermitian matrices `𝔭₀`. The form
`B(X, Y) = Re tr(XY)` is symmetric and invariant, positive definite on `𝔭₀` and negative definite
on `𝔨₀`. This file defines the orthonormal frames
`E_aa, (E_ab + E_ba)/√2, i(E_ba - E_ab)/√2` of `𝔭₀` and
`iE_aa, (E_ab - E_ba)/√2, i(E_ab + E_ba)/√2` of `𝔨₀`, indexed by pairs `(a, b)`.
-/

noncomputable section

namespace Langlands.RealReductive.DiracGL

open Matrix

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The trace pairing of matrix units: `tr(E_ab E_cd) = δ_bc δ_ad`. -/
theorem trace_single_mul_single (a b c d : Fin n) :
    trace (single a b (1 : ℂ) * single c d 1) = if b = c ∧ a = d then 1 else 0 := by
  simp only [trace, diag, Matrix.mul_apply, single_apply]
  by_cases hbc : b = c
  · by_cases had : a = d
    · subst hbc; subst had
      simp [Finset.sum_ite_eq, ite_and]
    · simp [had, ite_and, Finset.sum_ite_eq]
  · simp [hbc, ite_and, Finset.sum_ite_eq]

/-- `s = 1/√2`. -/
abbrev isq : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem isq_mul_isq : isq * isq = (1 / 2 : ℂ) := by
  rw [isq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- The orthonormal frame of the Hermitian matrices. -/
def pFrame (ab : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  if ab.1 = ab.2 then single ab.1 ab.1 1
  else if ab.1 < ab.2 then isq • (single ab.1 ab.2 1 + single ab.2 ab.1 1)
  else (isq * Complex.I) • (single ab.2 ab.1 1 - single ab.1 ab.2 1)

/-- The orthonormal frame of the skew-Hermitian matrices. -/
def kFrame (ab : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  if ab.1 = ab.2 then Complex.I • single ab.1 ab.1 1
  else if ab.1 < ab.2 then isq • (single ab.1 ab.2 1 - single ab.2 ab.1 1)
  else (isq * Complex.I) • (single ab.1 ab.2 1 + single ab.2 ab.1 1)

/-- The entries of `pFrame`. -/
theorem pFrame_apply (ab : Fin n × Fin n) (i j : Fin n) :
    pFrame ab i j =
      if ab.1 = ab.2 then (if ab.1 = i ∧ ab.1 = j then 1 else 0)
      else if ab.1 < ab.2 then
        isq * ((if ab.1 = i ∧ ab.2 = j then 1 else 0) + (if ab.2 = i ∧ ab.1 = j then 1 else 0))
      else (isq * Complex.I) *
        ((if ab.2 = i ∧ ab.1 = j then 1 else 0) - (if ab.1 = i ∧ ab.2 = j then 1 else 0)) := by
  by_cases h1 : ab.1 = ab.2
  · simp only [pFrame, h1, ite_true, single_apply]
  · by_cases h2 : ab.1 < ab.2
    · simp only [pFrame, h1, h2, ite_true, ite_false, Matrix.smul_apply, Matrix.add_apply,
        single_apply, smul_eq_mul]
    · simp only [pFrame, h1, h2, ite_false, Matrix.smul_apply,
        Matrix.sub_apply, single_apply, smul_eq_mul]

/-- The entries of `kFrame`. -/
theorem kFrame_apply (ab : Fin n × Fin n) (i j : Fin n) :
    kFrame ab i j =
      if ab.1 = ab.2 then Complex.I * (if ab.1 = i ∧ ab.1 = j then 1 else 0)
      else if ab.1 < ab.2 then
        isq * ((if ab.1 = i ∧ ab.2 = j then 1 else 0) - (if ab.2 = i ∧ ab.1 = j then 1 else 0))
      else (isq * Complex.I) *
        ((if ab.1 = i ∧ ab.2 = j then 1 else 0) + (if ab.2 = i ∧ ab.1 = j then 1 else 0)) := by
  by_cases h1 : ab.1 = ab.2
  · simp only [kFrame, h1, ite_true, Matrix.smul_apply, single_apply, smul_eq_mul]
  · by_cases h2 : ab.1 < ab.2
    · simp only [kFrame, h1, h2, ite_true, ite_false, Matrix.smul_apply,
        Matrix.sub_apply, single_apply, smul_eq_mul]
    · simp only [kFrame, h1, h2, ite_false, Matrix.smul_apply, Matrix.add_apply,
        single_apply, smul_eq_mul]

/-- The form `B(X, Y) = Re tr(XY)` on the real Lie algebra `𝔤𝔩_n(ℂ)`. -/
def traceForm : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => (trace (X * Y)).re)
    (fun X X' Y => by simp [Matrix.add_mul, trace_add])
    (fun r X Y => by simp [trace_smul])
    (fun X Y Y' => by simp [Matrix.mul_add, trace_add])
    (fun r X Y => by simp [trace_smul])

theorem traceForm_apply (X Y : Matrix (Fin n) (Fin n) ℂ) : traceForm X Y = (trace (X * Y)).re :=
  rfl

/-- The case analysis behind the pairings of the frames. -/
macro "frame_tac" : tactic => `(tactic|
  (split_ifs <;>
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, trace_add, trace_sub, trace_smul, trace_single_mul_single, smul_eq_mul] <;>
    (try split_ifs) <;> simp_all <;>
    first
    | (nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2])
    | (simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at *; omega)))

theorem traceForm_pFrame (ab cd : Fin n × Fin n) :
    traceForm (pFrame ab) (pFrame cd) = if ab = cd then 1 else 0 := by
  obtain ⟨a, b⟩ := ab
  obtain ⟨c, d⟩ := cd
  rw [traceForm_apply]
  simp only [pFrame]
  frame_tac

theorem traceForm_kFrame (ab cd : Fin n × Fin n) :
    traceForm (kFrame ab) (kFrame cd) = if ab = cd then -1 else 0 := by
  obtain ⟨a, b⟩ := ab
  obtain ⟨c, d⟩ := cd
  rw [traceForm_apply]
  simp only [kFrame]
  frame_tac

theorem traceForm_pFrame_kFrame (ab cd : Fin n × Fin n) :
    traceForm (pFrame ab) (kFrame cd) = 0 := by
  obtain ⟨a, b⟩ := ab
  obtain ⟨c, d⟩ := cd
  rw [traceForm_apply]
  simp only [pFrame, kFrame]
  frame_tac

theorem star_isq : star isq = isq := by simp [isq]

theorem star_isq_mul_I : star (isq * Complex.I) = -(isq * Complex.I) := by
  simp [isq, mul_comm]

theorem single_neg' (i j : Fin n) (c : ℂ) : single i j (-c) = -single i j c := by
  ext a b; simp only [single_apply, Matrix.neg_apply]; split_ifs <;> simp

theorem pFrame_conjTranspose (ab : Fin n × Fin n) : (pFrame ab)ᴴ = pFrame ab := by
  unfold pFrame
  split_ifs <;> simp [conjTranspose_add, conjTranspose_sub,
    single_neg', smul_sub] <;> abel

theorem kFrame_conjTranspose (ab : Fin n × Fin n) : (kFrame ab)ᴴ = -kFrame ab := by
  unfold kFrame
  split_ifs <;> simp [conjTranspose_add, conjTranspose_sub,
    single_neg', smul_sub, smul_add]

theorem traceForm_symm (X Y : Matrix (Fin n) (Fin n) ℂ) : traceForm X Y = traceForm Y X := by
  rw [traceForm_apply, traceForm_apply, trace_mul_comm]

theorem traceForm_invariant (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    traceForm ⁅X, Y⁆ Z = traceForm X ⁅Y, Z⁆ := by
  rw [traceForm_apply, traceForm_apply, Ring.lie_def, Ring.lie_def, Matrix.sub_mul,
    Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm Y (X * Z), Matrix.mul_assoc]

/-- The pairing of a skew-Hermitian and a Hermitian matrix vanishes. -/
theorem traceForm_eq_zero_of_skew_herm {Z X : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ = -Z)
    (hX : Xᴴ = X) : traceForm Z X = 0 := by
  rw [traceForm_apply]
  have h : star (trace (Z * X)) = -trace (Z * X) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hZ, hX, Matrix.mul_neg, trace_neg,
      trace_mul_comm]
  have := congrArg Complex.re h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith

/-- The two frames together. -/
def frame : (Fin n × Fin n) ⊕ (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℂ
  | Sum.inl ab => pFrame ab
  | Sum.inr ab => kFrame ab

theorem linearIndependent_frame : LinearIndependent ℝ (frame (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hpair : ∀ j, traceForm (∑ i, g i • frame i) (frame j) =
      g j * traceForm (frame j) (frame j) := by
    intro j
    rw [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    · intro i _ hij
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases i with ab | ab <;> rcases j with cd | cd
      · have : ab ≠ cd := fun h => hij (h ▸ rfl)
        simp [frame, traceForm_pFrame, this]
      · simp [frame, traceForm_pFrame_kFrame]
      · simp [frame, traceForm_symm (kFrame ab), traceForm_pFrame_kFrame]
      · have : ab ≠ cd := fun h => hij (h ▸ rfl)
        simp [frame, traceForm_kFrame, this]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h0 := hpair i
  rw [hg, map_zero, LinearMap.zero_apply] at h0
  rcases i with ab | ab
  · simpa [frame, traceForm_pFrame] using h0.symm
  · simpa [frame, traceForm_kFrame] using h0.symm

theorem span_frame : Submodule.span ℝ (Set.range (frame (n := n))) = ⊤ := by
  apply linearIndependent_frame.span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_matrix, Complex.finrank_real_complex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring

theorem range_frame :
    Set.range (frame (n := n)) = Set.range pFrame ∪ Set.range kFrame := by
  ext X
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩

/-- A matrix orthogonal to the Hermitian frame lies in the span of the skew-Hermitian frame,
and conversely. -/
theorem mem_span_kFrame_of_orthogonal {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : ∀ ab, traceForm Z (pFrame ab) = 0) : Z ∈ Submodule.span ℝ (Set.range kFrame) := by
  have hmem : Z ∈ Submodule.span ℝ (Set.range (frame (n := n))) := by rw [span_frame]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hcp : ∀ ab, c (Sum.inl ab) = 0 := by
    intro ab
    have h := hZ ab
    rw [← hc, map_sum, LinearMap.sum_apply, Fintype.sum_sum_type] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, frame, traceForm_pFrame,
      traceForm_symm (kFrame _) (pFrame ab), traceForm_pFrame_kFrame, mul_zero,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    exact h
  rw [← hc, Fintype.sum_sum_type]
  simp only [frame, hcp, zero_smul, Finset.sum_const_zero, zero_add]
  exact Submodule.sum_mem _ fun ab _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, rfl⟩)

theorem mem_span_pFrame_of_orthogonal {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ ab, traceForm X (kFrame ab) = 0) : X ∈ Submodule.span ℝ (Set.range pFrame) := by
  have hmem : X ∈ Submodule.span ℝ (Set.range (frame (n := n))) := by rw [span_frame]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hck : ∀ ab, c (Sum.inr ab) = 0 := by
    intro ab
    have h := hX ab
    rw [← hc, map_sum, LinearMap.sum_apply, Fintype.sum_sum_type] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, frame, traceForm_kFrame,
      traceForm_pFrame_kFrame, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_neg,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_eq_zero] at h
    exact h
  rw [← hc, Fintype.sum_sum_type]
  simp only [frame, hck, zero_smul, Finset.sum_const_zero, add_zero]
  exact Submodule.sum_mem _ fun ab _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, rfl⟩)

theorem lie_conjTranspose (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (⁅X, Y⁆)ᴴ = ⁅Yᴴ, Xᴴ⁆ := by
  rw [Ring.lie_def, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]

theorem bracket_kFrame_kFrame (i j : Fin n × Fin n) :
    ⁅kFrame i, kFrame j⁆ ∈ Submodule.span ℝ (Set.range kFrame) := by
  apply mem_span_kFrame_of_orthogonal
  intro ab
  apply traceForm_eq_zero_of_skew_herm _ (pFrame_conjTranspose ab)
  rw [lie_conjTranspose, kFrame_conjTranspose, kFrame_conjTranspose, Ring.lie_def, Ring.lie_def]
  noncomm_ring

theorem bracket_kFrame_pFrame (i j : Fin n × Fin n) :
    ⁅kFrame i, pFrame j⁆ ∈ Submodule.span ℝ (Set.range pFrame) := by
  apply mem_span_pFrame_of_orthogonal
  intro ab
  rw [traceForm_symm]
  apply traceForm_eq_zero_of_skew_herm (kFrame_conjTranspose ab)
  rw [lie_conjTranspose, kFrame_conjTranspose, pFrame_conjTranspose, Ring.lie_def, Ring.lie_def]
  noncomm_ring

theorem bracket_pFrame_pFrame (i j : Fin n × Fin n) :
    ⁅pFrame i, pFrame j⁆ ∈ Submodule.span ℝ (Set.range kFrame) := by
  apply mem_span_kFrame_of_orthogonal
  intro ab
  apply traceForm_eq_zero_of_skew_herm _ (pFrame_conjTranspose ab)
  rw [lie_conjTranspose, pFrame_conjTranspose, pFrame_conjTranspose, Ring.lie_def, Ring.lie_def]
  noncomm_ring

/-! ## The frames indexed by `Fin (n * n)` -/

/-- The Hermitian frame indexed by `Fin (n * n)`. -/
def pFrameFin (a : Fin (n * n)) : Matrix (Fin n) (Fin n) ℂ := pFrame (finProdFinEquiv.symm a)

/-- The skew-Hermitian frame indexed by `Fin (n * n)`. -/
def kFrameFin (a : Fin (n * n)) : Matrix (Fin n) (Fin n) ℂ := kFrame (finProdFinEquiv.symm a)

theorem range_pFrameFin : Set.range (pFrameFin (n := n)) = Set.range pFrame := by
  ext X
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨ab, rfl⟩; exact ⟨finProdFinEquiv ab, by simp [pFrameFin]⟩

theorem range_kFrameFin : Set.range (kFrameFin (n := n)) = Set.range kFrame := by
  ext X
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨ab, rfl⟩; exact ⟨finProdFinEquiv ab, by simp [kFrameFin]⟩

/-- **The Cartan frames of `𝔤𝔩_n(ℂ)`.** -/
theorem isCartanFrame :
    Dirac.IsCartanFrame (traceForm (n := n)) (pFrameFin (n := n)) (kFrameFin (n := n)) where
  symm := traceForm_symm
  invariant := traceForm_invariant
  orthonormal_p a b := by
    rw [pFrameFin, pFrameFin, traceForm_pFrame]
    simp only [Equiv.apply_eq_iff_eq]
  orthonormal_k i j := by
    rw [kFrameFin, kFrameFin, traceForm_kFrame]
    simp only [Equiv.apply_eq_iff_eq]
  orthogonal a i := by rw [pFrameFin, kFrameFin, traceForm_pFrame_kFrame]
  span_eq_top := by
    rw [range_pFrameFin, range_kFrameFin, ← range_frame, span_frame]
  bracket_kk i j := by rw [range_kFrameFin]; exact bracket_kFrame_kFrame _ _
  bracket_kp i a := by rw [range_pFrameFin]; exact bracket_kFrame_pFrame _ _
  bracket_pp a b := by rw [range_kFrameFin]; exact bracket_pFrame_pFrame _ _

/-! ## Expansions along the frames -/

theorem trace_real_of_herm {H X : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (hX : Xᴴ = X) :
    trace (H * X) = ((traceForm H X : ℝ) : ℂ) := by
  rw [traceForm_apply]
  have h : star (trace (H * X)) = trace (H * X) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hH, hX, trace_mul_comm]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem trace_real_of_skew {K Y : Matrix (Fin n) (Fin n) ℂ} (hK : Kᴴ = -K) (hY : Yᴴ = -Y) :
    trace (K * Y) = ((traceForm K Y : ℝ) : ℂ) := by
  rw [traceForm_apply]
  have h : star (trace (K * Y)) = trace (K * Y) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hK, hY, neg_mul_neg, trace_mul_comm]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

/-- The coefficients of an element of the span of the frames. -/
theorem frame_coeff {c : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ} (cd : Fin n × Fin n) :
    traceForm (∑ i, c i • frame i) (pFrame cd) = c (Sum.inl cd) ∧
      traceForm (∑ i, c i • frame i) (kFrame cd) = -c (Sum.inr cd) := by
  constructor
  · rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, frame, traceForm_pFrame,
      traceForm_symm (kFrame _) (pFrame cd), traceForm_pFrame_kFrame, mul_zero,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  · rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, frame, traceForm_kFrame,
      traceForm_pFrame_kFrame, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_neg,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Real expansion of a Hermitian matrix.** -/
theorem herm_expansion {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) :
    ∑ ab, traceForm H (pFrame ab) • pFrame ab = H := by
  have hmem : H ∈ Submodule.span ℝ (Set.range (frame (n := n))) := by rw [span_frame]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hk : ∀ cd, c (Sum.inr cd) = 0 := by
    intro cd
    have h1 := (frame_coeff (c := c) cd).2
    rw [hc, traceForm_eq_zero_of_skew_herm (kFrame_conjTranspose cd) hH |>.symm.trans
      (traceForm_symm _ _).symm |>.symm] at h1
    linarith
  conv_rhs => rw [← hc]
  rw [Fintype.sum_sum_type]
  simp only [frame, hk, zero_smul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← (frame_coeff (c := c) ab).1, hc]

/-- **Real expansion of a skew-Hermitian matrix.** -/
theorem skew_expansion {K : Matrix (Fin n) (Fin n) ℂ} (hK : Kᴴ = -K) :
    ∑ ab, traceForm K (kFrame ab) • kFrame ab = -K := by
  have hmem : K ∈ Submodule.span ℝ (Set.range (frame (n := n))) := by rw [span_frame]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hp : ∀ cd, c (Sum.inl cd) = 0 := by
    intro cd
    have h1 := (frame_coeff (c := c) cd).1
    rw [hc, traceForm_eq_zero_of_skew_herm hK (pFrame_conjTranspose cd)] at h1
    linarith
  conv_rhs => rw [← hc]
  rw [Fintype.sum_sum_type]
  simp only [frame, hp, zero_smul, Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← hc, (frame_coeff (c := c) ab).2, neg_smul]

theorem ofReal_smul_matrix (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ((r : ℂ)) • X = r • X := by
  ext i j; simp

/-- **Complex expansion along the Hermitian frame.** `∑_a tr(Z x_a) x_a = Z`. -/
theorem complex_expansion_p (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, trace (Z * pFrame ab) • pFrame ab = Z := by
  set H : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (Z + Zᴴ) with hHdef
  set K : Matrix (Fin n) (Fin n) ℂ := (2 * Complex.I)⁻¹ • (Z - Zᴴ) with hKdef
  have hH : Hᴴ = H := by
    rw [hHdef, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    simp
  have hK : Kᴴ = K := by
    rw [hKdef, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
      simp
    rw [this, neg_smul, ← smul_neg, neg_sub]
  have hZ : Z = H + Complex.I • K := by
    rw [hHdef, hKdef, smul_smul]
    have : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp
    rw [this, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  clear_value H K
  have htr : ∀ ab, trace (Z * pFrame ab) =
      ((traceForm H (pFrame ab) : ℝ) : ℂ) + Complex.I * ((traceForm K (pFrame ab) : ℝ) : ℂ) := by
    intro ab
    conv_lhs => rw [hZ]
    rw [Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul,
      trace_real_of_herm hH (pFrame_conjTranspose ab), trace_real_of_herm hK (pFrame_conjTranspose ab),
      smul_eq_mul]
  simp_rw [htr, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ofReal_smul_matrix,
    herm_expansion hH, herm_expansion hK]
  exact hZ.symm

/-- **Complex expansion along the skew-Hermitian frame.** `∑_i tr(Z y_i) y_i = -Z`. -/
theorem complex_expansion_k (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, trace (Z * kFrame ab) • kFrame ab = -Z := by
  set K₁ : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (Z - Zᴴ) with hK₁def
  set K₂ : Matrix (Fin n) (Fin n) ℂ := (2 * Complex.I)⁻¹ • (Z + Zᴴ) with hK₂def
  have hK₁ : K₁ᴴ = -K₁ := by
    rw [hK₁def, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg,
      neg_sub]
    simp
  have hK₂ : K₂ᴴ = -K₂ := by
    rw [hK₂def, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    have : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
      simp
    rw [this, neg_smul]
  have hZ : Z = K₁ + Complex.I • K₂ := by
    rw [hK₁def, hK₂def, smul_smul]
    have : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp
    rw [this, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  clear_value K₁ K₂
  have htr : ∀ ab, trace (Z * kFrame ab) =
      ((traceForm K₁ (kFrame ab) : ℝ) : ℂ) + Complex.I * ((traceForm K₂ (kFrame ab) : ℝ) : ℂ) := by
    intro ab
    conv_lhs => rw [hZ]
    rw [Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul,
      trace_real_of_skew hK₁ (kFrame_conjTranspose ab),
      trace_real_of_skew hK₂ (kFrame_conjTranspose ab), smul_eq_mul]
  simp_rw [htr, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ofReal_smul_matrix,
    skew_expansion hK₁, skew_expansion hK₂]
  conv_rhs => rw [hZ]
  rw [smul_neg, neg_add]

theorem trace_single_mul' (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℂ) :
    trace (single j i (1 : ℂ) * X) = X i j := by
  simp [trace, Matrix.mul_apply, single_apply, ite_and, Finset.sum_ite_eq]

/-- **The tensor identity of the Hermitian frame.** -/
theorem pFrame_tensor (i j k l : Fin n) :
    ∑ ab, pFrame ab i j * pFrame ab k l = if j = k ∧ i = l then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M k l)
    (complex_expansion_p (single j i (1 : ℂ)))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_single_mul',
    single_apply] at h
  exact h

/-- **The tensor identity of the skew-Hermitian frame.** -/
theorem kFrame_tensor (i j k l : Fin n) :
    ∑ ab, kFrame ab i j * kFrame ab k l = -(if j = k ∧ i = l then 1 else 0) := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M k l)
    (complex_expansion_k (single j i (1 : ℂ)))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_single_mul',
    Matrix.neg_apply, single_apply] at h
  exact h

end Langlands.RealReductive.DiracGL

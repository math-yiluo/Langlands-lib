import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentLanding
import Langlands.Representation.NormalizedIntertwining.Archimedean.BorelFlatWeight
import Langlands.Group.ClosedPolarCompact
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Presentations of adjacent intertwining operators for blocks of size one

For `F = ℝ` or `ℂ`, blocks of size one given by characters `χ_k` of `GL_1(F)`, and an adjacent
transposition `(i j)`, the unnormalized intertwining operator `M((i j), π, s)` has a meromorphic
presentation whose denominator is the reciprocal Gamma regularizer of the rank-one chart. See the
paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape MeasureTheory Set
open RealSwapLandingRankOne (cotan)
open ComplexUnitary (chartCompact chartNormSq swapRadial)
open ComplexRankOneChart (weightParity)

variable {n : ℕ} {i j : Fin n}

/-! ### Local bounds -/

/-- A function continuous on `X × Y` is bounded on `U × K` for a compact `K` and some
neighbourhood `U` of any given point. -/
theorem exists_nhds_bound_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {Φ : Y → X → ℂ}
    (hΦ : Continuous fun p : X × Y => Φ p.2 p.1) (x₀ : X) :
    ∃ U ∈ 𝓝 x₀, ∃ M : ℝ, ∀ x ∈ U, ∀ y ∈ K, ‖Φ y x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (f := fun y => Φ y x₀)
    (hΦ.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
  have h := hK.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x y => ‖Φ y x‖ < M₀ + 1) fun y hy =>
      (hΦ.norm.continuousAt (x := (x₀, y))).eventually
        (gt_mem_nhds (lt_of_le_of_lt (hM₀ y hy) (lt_add_one M₀)))
  exact ⟨_, h, M₀ + 1, fun x hx y hy => (hx y hy).le⟩

theorem isCompact_unitaryCompact_set (F : Type) [RCLike F] (n : ℕ) :
    IsCompact (unitaryCompact F n : Set (Langlands.GeneralLinear n F)) := by
  have h := Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup
    (MonoidHom.id (Langlands.GeneralLinear n F)) Topology.IsClosedEmbedding.id
  convert h using 1
  ext g
  exact (Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup
    (MonoidHom.id (Langlands.GeneralLinear n F)) g).symm

theorem compactSpace_unitaryCompact_rclike {F : Type} [RCLike F] (n : ℕ) : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryCompact_set F n)

theorem mem_permutationInversions_adjacentPerm (hij : (j : ℕ) = (i : ℕ) + 1) :
    (i, j) ∈ permutationInversions (singletons n).length (adjacentPerm i j) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · change i < j
    exact Fin.lt_def.mpr (by omega)
  · change Equiv.swap i j j < Equiv.swap i j i
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact Fin.lt_def.mpr (by omega)

/-! ### The real case -/

section Real

theorem real_integral_comp_mul (μ : AdditiveHaarMeasure ℝ) (φ : ℝ → ℂ) (c : ℝˣ) :
    ∫ z, φ ((c : ℝ) * z) ∂μ.measure =
      (((normalizedAbsUnits ℝ c : ℝ≥0) : ℝ) : ℂ)⁻¹ * ∫ z, φ z ∂μ.measure := by
  have h := Measure.integral_comp_smul μ.measure φ (c : ℝ)
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at h
  rw [h, normalizedAbsUnits_apply, Module.finrank_self, pow_one, Real.norm_eq_abs, abs_inv,
    Complex.real_smul, Complex.ofReal_inv]

theorem real_adjacent_dominated {π : Blocks ℝ (singletons n)} {s : Fin n → ℂ}
    (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℝ)
    (hu : 0 < (s i - s j + (d i).exponent - (d j).exponent).re)
    (f : inducedKFinite π s) (g₀ : Langlands.GeneralLinear n ℝ) :
    ∃ U ∈ 𝓝 g₀, ∃ bound : ℝ → ℝ, Integrable bound μ.measure ∧
      ∀ z, ∀ g ∈ U, ‖f.val (adjacentSignedChart ℝ i j (by omega) z * g)‖ ≤ bound z := by
  obtain ⟨U, hU, M, hM⟩ := exists_nhds_bound_of_isCompact (isCompact_unitaryCompact_set ℝ n)
    (Φ := fun k g => f.val (k * g))
    (f.2.1.1.continuous.comp (continuous_snd.mul continuous_fst)) g₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (s i - s j + (d i).exponent - (d j).exponent).re + 1 := ⟨_, rfl⟩
  refine ⟨U, hU, fun z => M * (1 + ‖z‖ ^ 2) ^ (-r / 2), ?_, fun z g hg => ?_⟩
  · refine (integrable_rpow_neg_one_add_norm_sq ?_).const_mul M
    rw [Module.finrank_self]
    push_cast
    linarith
  · have ha : 0 < 1 + z ^ 2 := by positivity
    obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.pi / 2 - Real.arctan z := ⟨_, rfl⟩
    have hsin : Real.sin θ = 1 / √(1 + z ^ 2) := by
      rw [hθdef, Real.sin_pi_div_two_sub, Real.cos_arctan]
    have hθ : 0 < Real.sin θ := by
      rw [hsin]
      positivity
    have hcot : cotan θ = z := by
      have hsq : 0 < √(1 + z ^ 2) := Real.sqrt_pos.mpr ha
      rw [cotan, hsin, hθdef, Real.cos_pi_div_two_sub, Real.sin_arctan]
      field_simp
    have heval := eval_adjacentSignedChart_real d hχ hij f g hθ
    rw [hcot] at heval
    rw [heval, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hθ]
    have hk := hM g hg (blockRotation n i θ) (blockRotation_mem_unitaryCompact n i θ)
    have hw : Real.sin θ ^ (s i - s j + (d i).exponent - (d j).exponent + 1).re =
        (1 + ‖z‖ ^ 2) ^ (-r / 2) := by
      rw [hsin, Real.norm_eq_abs, sq_abs, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le,
        ← Real.rpow_mul ha.le, hr]
      congr 1
      simp only [Complex.add_re, Complex.one_re]
      ring
    rw [hw, mul_comm]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem real_chartRegularizer_ne_zero {u : ℂ} (hu : 0 < u.re) :
    RealRankOneMoments.chartRegularizer u ≠ 0 := by
  unfold RealRankOneMoments.chartRegularizer
  apply mul_ne_zero <;> apply inv_ne_zero <;> apply Complex.Gamma_ne_zero_of_re_pos
  · simp
    linarith
  · simp
    linarith

/-- A real singleton swap has a presentation with a chosen entire regularizer
of its angle integrals, provided it is nonzero on the convergence half-plane. -/
theorem exists_real_adjacentPresentation_of_angleIntegral (hij : (j : ℕ) = (i : ℕ) + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℝ) (r : ℂ → ℂ) (hr : Differentiable ℂ r)
    (hrne : ∀ u, 0 < u.re → r u ≠ 0)
    (hangle : ∀ (f : inducedKFinite π 0) (k : Matrix.unitaryGroup (Fin n) ℝ),
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ u, 0 < u.re →
        let W := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) *
          f.val (blockRotation n i θ * Unitary.toUnits k)
        IntegrableOn W (Ioo 0 Real.pi) ∧ H u = r u * ∫ θ in Ioo 0 Real.pi, W θ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsUnnormalizedPresentation μ (adjacentPerm i j) π P ∧
        P.den = fun s => r (s i - s j + (d i).exponent - (d j).exponent) := by
  classical
  have hji : j ≠ i := by omega
  let u : (Fin n → ℂ) → ℂ := fun s => s i - s j + (d i).exponent - (d j).exponent
  have hu_diff : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  let C : Set (Fin n → ℂ) := {s | 0 < (u s).re}
  have hC : IsOpen C := isOpen_lt continuous_const (Complex.continuous_re.comp hu_diff.continuous)
  let s₀ : Fin n → ℂ := fun k => if k = i then 1 - (d i).exponent + (d j).exponent else 0
  have hs₀ : s₀ ∈ C := by
    change 0 < (s₀ i - s₀ j + (d i).exponent - (d j).exponent).re
    simp only [s₀, hji, ↓reduceIte]
    ring_nf
    simp
  have hA : ∀ s ∈ C, ∃ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s),
      IsIntertwiningIntegral μ (adjacentPerm i j) π s A :=
    fun s hs => exists_adjacentIntertwining hij (realSingletonChar d) hχ hχmem μ
      (real_integral_comp_mul μ) fun f g₀ => real_adjacent_dominated d hχ hij μ hs f g₀
  let A : ∀ s, InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s) := fun s =>
    if hs : s ∈ C then (hA s hs).choose else 0
  have hAspec : ∀ s ∈ C, IsIntertwiningIntegral μ (adjacentPerm i j) π s (A s) := by
    intro s hs
    simp only [A, hs, ↓reduceDIte]
    exact (hA s hs).choose_spec
  let den : (Fin n → ℂ) → ℂ := fun s => r (u s)
  have hden : Differentiable ℂ den := hr.comp hu_diff
  have hden_ne : ∀ s ∈ C, den s ≠ 0 := fun s hs => hrne (u s) hs
  have hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact ℝ n), ∃ G : (Fin n → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C, G s = den s *
        kRestriction _ ((A s).1 (borelFlatWeight.shift (realSingletonChar d) hχ hχmem 0 s f)) k := by
    intro f k
    let flat (s : Fin n → ℂ) := borelFlatWeight.shift (realSingletonChar d) hχ hχmem 0 s f
    have hself : flat 0 = f := FlatWeight.shift_self (realSingletonChar d) borelFlatWeight
      hχ hχmem 0 f
    have hflat (s : Fin n → ℂ) (k' : unitaryCompact ℝ n) :
        (flat s).val k'.val = (flat 0).val k'.val := by
      rw [hself]
      exact congrFun (FlatWeight.kRestriction_shift (realSingletonChar d) borelFlatWeight
        hχ hχmem 0 s f) k'
    obtain ⟨H, hHd, hHe⟩ := hangle f (compactToUnitary k)
    obtain ⟨G, hGd, hGs⟩ := exists_differentiable_real_adjacentSwapIntegral_of_angleIntegral
      d hχ hij μ flat hflat (compactToUnitary k) r hHd (by simpa only [hself] using hHe)
    refine ⟨G, hGd, fun s hs => ?_⟩
    rw [(hGs s hs).2]
    congr 1
    rw [kRestriction_apply, ← ((hAspec s hs) _ _).2, toUnits_compactToUnitary]
    rfl
  obtain ⟨P, hPden, hPval⟩ := exists_meromorphicFamily_of_continuation
    (χ := realSingletonChar d) (χ' := fun k => realSingletonChar d ((adjacentPerm i j)⁻¹ k))
    (h := borelFlatWeight) (h' := borelFlatWeight) (hχ := hχ) (hχmem := hχmem)
    (hχ' := fun k => hχ ((adjacentPerm i j)⁻¹ k)) (hχ'mem := fun k => hχmem _)
    (θ' := permutedParameter (adjacentPerm i j)) (fun k => differentiable_apply _) hC
    ⟨s₀, hs₀⟩ A hden hden_ne hG
  refine ⟨P, ⟨((d j).exponent - (d i).exponent).re, fun s hs => ?_⟩, hPden⟩
  have hsC : s ∈ C := by
    have h := hs _ (mem_permutationInversions_adjacentPerm hij)
    change 0 < (s i - s j + (d i).exponent - (d j).exponent).re
    simp only [Complex.sub_re, Complex.add_re] at h ⊢
    linarith
  refine ⟨?_, ?_⟩
  · change P.den s ≠ 0
    rw [hPden]
    exact hden_ne s hsC
  · rw [hPval s hsC]
    exact hAspec s hsC

/-- For real singleton characters the adjacent swap has an unnormalized presentation.
The conclusion is existence only; the proof uses the product of the two reciprocal Gamma
factors as the denominator. -/
theorem exists_real_adjacentPresentation (hij : (j : ℕ) = (i : ℕ) + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℝ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsUnnormalizedPresentation μ (adjacentPerm i j) π P := by
  obtain ⟨P, hP, _⟩ := exists_real_adjacentPresentation_of_angleIntegral hij d hχ hχmem μ
    RealRankOneMoments.chartRegularizer RealRankOneMoments.differentiable_chartRegularizer
    (fun _ hu => real_chartRegularizer_ne_zero hu) (by
      intro f k
      have hp : (i : ℕ) + 1 < n := hij ▸ j.isLt
      obtain ⟨D, hD⟩ := RealBlockFourierFinite.exists_trigPoly_of_mem_kFiniteVectors hp
        f.2.1.1.continuous f.2.2
      exact RealRankOneFourier.exists_differentiable_trigPolyIntegral
        (hD (Unitary.toUnits k) k.2))
  exact ⟨P, hP⟩

end Real

/-! ### The complex case -/

section Complex

private theorem integral_comp_complex_mul_volume (φ : ℂ → ℂ) {r : ℂ} (hr : r ≠ 0) :
    (∫ z, φ (r * z)) = (((‖r‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∫ z, φ z := by
  have hnorm : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hcoe : (‖r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm.ne'
  let u : Circle := ⟨r / (‖r‖ : ℂ),
    mem_sphere_zero_iff_norm.mpr (by simp [hnorm.ne'])⟩
  have hrotate (z : ℂ) : ‖r‖ • rotation u z = r * z := by
    rw [rotation_apply, Complex.real_smul]
    change (‖r‖ : ℂ) * (r / (‖r‖ : ℂ) * z) = r * z
    field_simp
  calc
    _ = ∫ z : ℂ, φ (‖r‖ • rotation u z) := by simp only [hrotate]
    _ = ∫ z : ℂ, φ (‖r‖ • z) :=
      MeasureTheory.integral_comp (rotation u) (fun z : ℂ => φ (‖r‖ • z))
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume φ ‖r‖ (hR := norm_nonneg r),
        Complex.finrank_real_complex, Complex.real_smul]

theorem complex_integral_comp_mul (μ : AdditiveHaarMeasure ℂ) (φ : ℂ → ℂ) (c : ℂˣ) :
    ∫ z, φ ((c : ℂ) * z) ∂μ.measure =
      (((normalizedAbsUnits ℂ c : ℝ≥0) : ℝ) : ℂ)⁻¹ * ∫ z, φ z ∂μ.measure := by
  rw [Measure.isAddLeftInvariant_eq_smul μ.measure volume, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_comp_complex_mul_volume φ c.ne_zero,
    normalizedAbsUnits_apply, Complex.finrank_real_complex, mul_smul_comm, Complex.ofReal_inv]

theorem complex_adjacent_dominated {π : Blocks ℂ (singletons n)} {s : Fin n → ℂ}
    (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : AdditiveHaarMeasure ℂ)
    (hu : 0 < (s i - s j + (d i).exponent - (d j).exponent).re)
    (f : inducedKFinite π s) (g₀ : Langlands.GeneralLinear n ℂ) :
    ∃ U ∈ 𝓝 g₀, ∃ bound : ℂ → ℝ, Integrable bound μ.measure ∧
      ∀ z, ∀ g ∈ U, ‖f.val (adjacentSignedChart ℂ i j (by omega) z * g)‖ ≤ bound z := by
  have hp : (i : ℕ) + 2 ≤ n := by omega
  obtain ⟨U, hU, M, hM⟩ := exists_nhds_bound_of_isCompact (isCompact_unitaryCompact_set ℂ n)
    (Φ := fun k g => f.val (k * g))
    (f.2.1.1.continuous.comp (continuous_snd.mul continuous_fst)) g₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * (s i - s j + (d i).exponent - (d j).exponent).re + 2 :=
    ⟨_, rfl⟩
  refine ⟨U, hU, fun z => M * (1 + ‖z‖ ^ 2) ^ (-r / 2), ?_, fun z g hg => ?_⟩
  · refine (integrable_rpow_neg_one_add_norm_sq ?_).const_mul M
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  · rw [eval_adjacentSignedChart_complex d hχ hij hp f g z, norm_mul]
    have hk := hM g hg (Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)))
      (ComplexBlock.blockU i hp (chartCompact z)).2
    have ha : 0 < chartNormSq z := by
      unfold chartNormSq
      positivity
    have hw : ‖swapRadial (s i - s j + (d i).exponent - (d j).exponent) z‖ =
        (1 + ‖z‖ ^ 2) ^ (-r / 2) := by
      rw [swapRadial, Complex.norm_exp, Real.rpow_def_of_pos (by positivity)]
      congr 1
      simp only [hr, chartNormSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.one_re, mul_zero, sub_zero]
      ring
    rw [hw, mul_comm]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem complex_chartRegularizer_ne_zero (parity : ℕ) {u : ℂ} (hu : 0 < u.re) :
    ComplexRankOneMoments.chartRegularizer parity u ≠ 0 := by
  unfold ComplexRankOneMoments.chartRegularizer
  apply inv_ne_zero
  apply Complex.Gamma_ne_zero_of_re_pos
  simp
  positivity

/-- **Presentation for an adjacent transposition over `ℂ`.** For blocks of size one given by the
characters of the data `d`, the operator `M((i j), π, ·)` has an unnormalized presentation.
The conclusion is existence only; the proof constructs the presentation with denominator
`Γ(u + p/2)⁻¹`, `u = s_i - s_j + e_i - e_j`, where `p` is the parity of the sum of the two
weights. -/
theorem exists_complex_adjacentPresentation (hij : (j : ℕ) = (i : ℕ) + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℂ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsUnnormalizedPresentation μ (adjacentPerm i j) π P := by
  classical
  have hji : j ≠ i := by omega
  let u : (Fin n → ℂ) → ℂ := fun s => s i - s j + (d i).exponent - (d j).exponent
  have hu_diff : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  let C : Set (Fin n → ℂ) := {s | 0 < (u s).re}
  have hC : IsOpen C := isOpen_lt continuous_const (Complex.continuous_re.comp hu_diff.continuous)
  let s₀ : Fin n → ℂ := fun k => if k = i then 1 - (d i).exponent + (d j).exponent else 0
  have hs₀ : s₀ ∈ C := by
    change 0 < (s₀ i - s₀ j + (d i).exponent - (d j).exponent).re
    simp only [s₀, hji, ↓reduceIte]
    ring_nf
    simp
  have hA : ∀ s ∈ C, ∃ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s),
      IsIntertwiningIntegral μ (adjacentPerm i j) π s A :=
    fun s hs => exists_adjacentIntertwining hij (complexSingletonChar d) hχ hχmem μ
      (complex_integral_comp_mul μ) fun f g₀ => complex_adjacent_dominated d hχ hij μ hs f g₀
  let A : ∀ s, InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s) := fun s =>
    if hs : s ∈ C then (hA s hs).choose else 0
  have hAspec : ∀ s ∈ C, IsIntertwiningIntegral μ (adjacentPerm i j) π s (A s) := by
    intro s hs
    simp only [A, hs, ↓reduceDIte]
    exact (hA s hs).choose_spec
  let den : (Fin n → ℂ) → ℂ := fun s =>
    ComplexRankOneMoments.chartRegularizer (weightParity (d i) (d j)) (u s)
  have hden : Differentiable ℂ den :=
    Complex.differentiable_one_div_Gamma.comp (hu_diff.add_const _)
  have hden_ne : ∀ s ∈ C, den s ≠ 0 := fun s hs => complex_chartRegularizer_ne_zero _ hs
  have hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact ℂ n), ∃ G : (Fin n → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C, G s = den s *
        kRestriction _
          ((A s).1 (borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)) k := by
    intro f k
    obtain ⟨G, hGd, hGs⟩ := exists_differentiable_complex_adjacentSwapIntegral d hχ hij μ
      (fun s => borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)
      (fun s k' => by
        have h1 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 s f) k'
        have h2 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 0 f) k'
        exact h1.trans h2.symm)
      (compactToUnitary k)
    refine ⟨G, hGd, fun s hs => ?_⟩
    rw [(hGs s hs).2]
    congr 1
    rw [kRestriction_apply, ← ((hAspec s hs) _ _).2, toUnits_compactToUnitary]
    rfl
  obtain ⟨P, hPden, hPval⟩ := exists_meromorphicFamily_of_continuation
    (χ := complexSingletonChar d) (χ' := fun k => complexSingletonChar d ((adjacentPerm i j)⁻¹ k))
    (h := borelFlatWeight) (h' := borelFlatWeight) (hχ := hχ) (hχmem := hχmem)
    (hχ' := fun k => hχ ((adjacentPerm i j)⁻¹ k)) (hχ'mem := fun k => hχmem _)
    (θ' := permutedParameter (adjacentPerm i j)) (fun k => differentiable_apply _) hC
    ⟨s₀, hs₀⟩ A hden hden_ne hG
  refine ⟨P, ((d j).exponent - (d i).exponent).re, fun s hs => ?_⟩
  have hsC : s ∈ C := by
    have h := hs _ (mem_permutationInversions_adjacentPerm hij)
    change 0 < (s i - s j + (d i).exponent - (d j).exponent).re
    simp only [Complex.sub_re, Complex.add_re] at h ⊢
    linarith
  refine ⟨?_, ?_⟩
  · change P.den s ≠ 0
    rw [hPden]
    exact hden_ne s hsC
  · rw [hPval s hsC]
    exact hAspec s hsC

end Complex

end Langlands.NormalizedIntertwining.Archimedean

import Langlands.Stabilization.Local.WeightedReal.HeightEstimates
import Langlands.Stabilization.Local.WeightedReal.HeightFourierProof
import Langlands.Stabilization.Local.WeightedReal.HeightDecayProof
import Langlands.Stabilization.Local.WeightedReal.HeightTypeProof
import Mathlib.Tactic.FieldSimp

/-! # Elliptic estimates from the Fourier integrals in descent -/

noncomputable section

open Langlands.Analysis Langlands.Endoscopy.Archimedean.PW MeasureTheory Set
open scoped Manifold RealInnerProductSpace SchwartzMap NNReal FourierTransform ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

private def coords (n : ℕ) : Parameter n ≃L[ℂ] (Fin n → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)

private def coordNorm (n : ℕ) : ℝ := ‖(coords n).symm.toContinuousLinearMap‖

private theorem coordNorm_nonneg (n : ℕ) : 0 ≤ coordNorm n := norm_nonneg _

private theorem coord_bound (w : Parameter n) : ‖w‖ ≤ coordNorm n * ‖WithLp.ofLp w‖ :=
  (coords n).symm.toContinuousLinearMap.le_opNorm (WithLp.ofLp w)

private theorem re_bound (w : Parameter n) : ‖fun j => (w j).re‖ ≤ ‖realPart w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  simpa [Endoscopy.Archimedean.PW.realPart] using (PiLp.norm_apply_le (realPart w) j)

private theorem type_slice {g : V → ℂ} {r : ℝ} (hr : 0 < r) (hg : HasHeightType g r)
    (N : ℕ) : SliceBound r N (fun w : Parameter n => heightLaplace g (WithLp.ofLp w)) := by
  obtain ⟨D, hD, hd⟩ := hg.2.2 N
  have hn := coordNorm_nonneg n
  refine ⟨D * (1 + coordNorm n) ^ N, by positivity, fun w => ?_⟩
  have hw : 1 + ‖w‖ ≤ (1 + coordNorm n) * (1 + ‖WithLp.ofLp w‖) := by
    nlinarith [coord_bound w, norm_nonneg (WithLp.ofLp w)]
  have he : ‖heightLaplace g (WithLp.ofLp w)‖ * (1 + ‖WithLp.ofLp w‖) ^ N ≤
      D * Real.exp (r * ‖realPart w‖) := by
    refine (hd _).trans ?_
    gcongr
    exact re_bound w
  simp only [weight, NNReal.coe_zero, add_zero, Real.exp_neg]
  rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ ((1 + coordNorm n) * (1 + ‖WithLp.ofLp w‖)) ^ N *
        ‖heightLaplace g (WithLp.ofLp w)‖ := by gcongr
    _ = (‖heightLaplace g (WithLp.ofLp w)‖ * (1 + ‖WithLp.ofLp w‖) ^ N) *
        (1 + coordNorm n) ^ N := by rw [mul_pow]; ring
    _ ≤ _ := by rw [mul_right_comm D]; gcongr

private def axisPoint (u : V) : Parameter n := WithLp.toLp 2 (shiftedHeightParameter 0 u)

private theorem axis_surj (w : Parameter n) (hw : realPart w = 0) : ∃ u : V, w = axisPoint u := by
  refine ⟨WithLp.toLp 2 (fun j => (w j).im / (2 * Real.pi)), ?_⟩
  ext j
  apply Complex.ext
  · have hh := congrArg (fun v : Parameter n => v j) hw
    simp only [axisPoint, PiLp.toLp_apply, shiftedHeightParameter, PiLp.zero_apply,
      Complex.ofReal_zero, zero_add, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    simpa [Endoscopy.Archimedean.PW.realPart] using hh
  · simp only [axisPoint, PiLp.toLp_apply, shiftedHeightParameter, PiLp.zero_apply,
      Complex.ofReal_zero, zero_add, Complex.mul_I_im, Complex.ofReal_re]
    field_simp

private theorem axis_bound (u : V) : ‖axisPoint u‖ ≤ coordNorm n * (2 * Real.pi) * ‖u‖ := by
  refine (coord_bound _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (coordNorm_nonneg n)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  simp only [axisPoint, PiLp.toLp_apply, shiftedHeightParameter, PiLp.zero_apply,
    Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u j) (by positivity)

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  {ι κ : Type*}

private theorem lift_axis (m : ι → ℝ≥0) (F : T →ₗ[ℂ] (fixedHeightData n m).Family)
    (N : ℕ) (β : Seminorm ℂ T) (hβ : Continuous β)
    (hf : ∀ τ f (u : V), ‖F f τ (axisPoint (n := n) u)‖ * (1 + (m τ : ℝ) + ‖u‖) ^ N ≤ β f) :
    ∃ q : Seminorm ℂ T, Continuous q ∧ ∀ f τ (w : Parameter n), realPart w = 0 →
      (1 + (m τ : ℝ) + ‖w‖) ^ N * ‖F f τ w‖ ≤ q f := by
  let c := coordNorm n * (2 * Real.pi)
  have hn := coordNorm_nonneg n
  have hc : 0 ≤ c := by unfold c; positivity
  let K := NNReal.mk ((1 + c) ^ N) (by positivity)
  refine ⟨K • β, ?_, ?_⟩
  · exact continuous_const.mul hβ
  intro f τ w hw
  obtain ⟨u, rfl⟩ := axis_surj w hw
  have h : 1 + (m τ : ℝ) + ‖axisPoint u‖ ≤ (1 + c) * (1 + (m τ : ℝ) + ‖u‖) := by
    have h₁ : ‖axisPoint u‖ ≤ c * ‖u‖ := axis_bound u
    nlinarith [mul_nonneg hc (m τ).coe_nonneg, norm_nonneg u]
  calc
    _ ≤ ((1 + c) * (1 + (m τ : ℝ) + ‖u‖)) ^ N * ‖F f τ (axisPoint u)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h N) (norm_nonneg _)
    _ = (1 + c) ^ N * (‖F f τ (axisPoint u)‖ * (1 + (m τ : ℝ) + ‖u‖) ^ N) := by
      rw [mul_pow, mul_assoc, mul_comm _ ‖_‖]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf τ f u) (by positivity : 0 ≤ (1 + c) ^ N)

private theorem slice_sum (s : Finset κ) (d : κ → ℂ) (r : ℝ) (N : ℕ)
    (G : κ → Parameter n → ℂ) (h : ∀ k ∈ s, SliceBound r N (G k)) :
    SliceBound r N (fun w => ∑ k ∈ s, d k * G k w) := by
  classical
  unfold SliceBound at h
  choose! D hD hd using h
  refine ⟨∑ k ∈ s, ‖d k‖ * D k, Finset.sum_nonneg (fun k hk =>
    mul_nonneg (norm_nonneg _) (hD k hk)), ?_⟩
  intro w
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg _ _ _ _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hd k hk w) (norm_nonneg _)

private theorem coefficient_smooth (J : 𝓢(V, ℂ)) : ContDiff ℝ ∞ (heightCoefficient J) :=
  (𝓕 J : 𝓢(V, ℂ)).smooth ⊤

private theorem coefficient_add (J J' : 𝓢(V, ℂ)) (x : V) :
    heightCoefficient (J + J' : 𝓢(V, ℂ)) x = heightCoefficient J x + heightCoefficient J' x := by
  change SchwartzMap.fourierTransformCLM ℂ (J + J') x = _
  rw [map_add]
  rfl

private theorem coefficient_smul (J : 𝓢(V, ℂ)) (a : ℂ) (x : V) :
    heightCoefficient (a • J : 𝓢(V, ℂ)) x = a * heightCoefficient J x := by
  change SchwartzMap.fourierTransformCLM ℂ (a • J) x = _
  rw [map_smul]
  rfl

private theorem laplace_integral (g : V → ℂ) (z : Fin n → ℂ) :
    heightLaplace g z = ∫ x : V, Complex.exp (∑ j, z j * (x j : ℂ)) * g x := by
  change (∫ x : V, Complex.exp (-∑ j, (-z) j * (x j : ℂ)) * g x) = _
  simp [Finset.sum_neg_distrib]

omit [TopologicalSpace T] in
private theorem transform_linear (m : ι → ℝ≥0) (s : Finset κ) (d : κ → ℂ)
    (g : κ → ι → T → V → ℂ) (hc : ∀ k ∈ s, ∀ τ f, Continuous (g k τ f))
    (hs : ∀ k ∈ s, ∀ τ f, HasCompactSupport (g k τ f))
    (ha : ∀ k τ f f' x, g k τ (f + f') x = g k τ f x + g k τ f' x)
    (hm : ∀ k τ (a : ℂ) f x, g k τ (a • f) x = a * g k τ f x) :
    ∃ F : T →ₗ[ℂ] (fixedHeightData n m).Family, ∀ f τ (w : Parameter n),
      F f τ w = ∑ k ∈ s, d k * heightLaplace (g k τ f) (WithLp.ofLp w) := by
  have hi (k) (hk : k ∈ s) (τ) (f : T) (z : Fin n → ℂ) :
      Integrable (fun x : V => Complex.exp (∑ j, z j * (x j : ℂ)) * g k τ f x) := by
    have h : Continuous (fun x : V => Complex.exp (∑ j, z j * (x j : ℂ))) := by fun_prop
    exact (h.mul (hc k hk τ f)).integrable_of_hasCompactSupport ((hs k hk τ f).mul_left)
  refine ⟨{ toFun := fun f τ w => ∑ k ∈ s, d k * heightLaplace (g k τ f) (WithLp.ofLp w)
            map_add' := ?_
            map_smul' := ?_ }, fun _ _ _ => rfl⟩
  · intro f f'
    funext τ w
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp_rw [laplace_integral, ha, mul_add]
    rw [integral_add (hi k hk τ f _) (hi k hk τ f' _), mul_add]
  · intro a f
    funext τ w
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp_rw [laplace_integral, hm, mul_left_comm _ a (g k τ f _), integral_const_mul]
    rw [mul_left_comm]

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

omit [TopologicalSpace T] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] in
private theorem profile_control {C : κ → Type*} [∀ k, NormedAddCommGroup (C k)]
    [∀ k, NormedSpace ℝ (C k)] (p : V →L[ℝ] B) (b : ManifoldTestFunction 𝓘(ℝ, B) B)
    (s : Finset κ) (q : ∀ k, V →L[ℝ] C k) (S : ∀ k, Set (C k))
    (J : κ → ι → T →ₗ[ℂ] 𝓢(V, ℂ)) (hpq : ∀ k ∈ s, Function.Injective (p.prod (q k)))
    (hS : ∀ k ∈ s, IsCompact (S k))
    (hs : ∀ k ∈ s, ∀ τ f, MapsTo (q k) (tsupport (heightCoefficient (J k τ f))) (S k)) :
    ∃ r : Radius, ∀ k ∈ s, ∀ τ f,
      let g := fun x => heightCoefficient (J k τ f) x * b.val (p x)
      Continuous g ∧ HasCompactSupport g ∧ HasHeightType g r := by
  classical
  have hk (k) (h : k ∈ s) :=
    (heightType n B (C k)).2 p (q k) (hpq k h) b (S k) (hS k h)
  choose! K t hK _ hprof using hk
  have hL := s.isCompact_biUnion hK
  obtain ⟨r, hr, ht⟩ := (heightType n B B).1 _ hL
  refine ⟨⟨r, hr⟩, ?_⟩
  intro k h τ f g
  obtain ⟨hd, hsub, -⟩ := hprof k h _ (coefficient_smooth (J k τ f)) (hs k h τ f)
  have hsub' : tsupport g ⊆ ⋃ i ∈ s, K i := hsub.trans (subset_biUnion_of_mem h)
  exact ⟨hd.continuous, hL.of_isClosed_subset (isClosed_tsupport _) hsub', ht g hd hsub'⟩

private theorem cutoff_of_schwartz (p : V →L[ℝ] B) (i : B →L[ℝ] V)
    (hp : ∀ X t, ⟪i t, X⟫ = ⟪t, p X⟫) (b : ManifoldTestFunction 𝓘(ℝ, B) B)
    (J : 𝓢(V, ℂ)) (u : V) : spectralCutoff i J b.val u =
      heightHat (fun x => heightCoefficient J x * b.val (p x)) u := by
  let g : 𝓢(B, ℂ) := b.hasCompactSupport.toSchwartzMap (contMDiff_iff_contDiff.mp b.contMDiff)
  have hg : Integrable (fun t => heightHat b.val (-t)) := by
    simp_rw [heightHat_neg]
    exact (𝓕 g : 𝓢(B, ℂ)).integrable
  exact ((projectedFourier i p hp J b.val J.continuous J.integrable g.continuous g.integrable hg).2.2
    (𝓕 J : 𝓢(V, ℂ)).integrable).2 u

set_option maxHeartbeats 800000 in
/-- MW V.1.2 (1) and (2) for a finite descent sum with a fixed inducing Levi:
the linear family of Laplace transforms, its elliptic estimates and its value
on the imaginary axis as the projected cutoff of the full spectral function. -/
theorem heightEstimates (n : ℕ)
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (T : Type*) [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
    (ι κ : Type*) (C : κ → Type*) [∀ k, NormedAddCommGroup (C k)] [∀ k, NormedSpace ℝ (C k)] :
    HeightEstimatesStatement n B T ι κ C := by
  intro p i hp b m s d q S J hpq hS hs hbound
  let E := EuclideanSpace ℝ (Fin n)
  let g := fun k τ f (x : E) => heightCoefficient (J k τ f) x * b.val (p x)
  obtain ⟨r, hr⟩ := profile_control p b s q S J hpq hS hs
  have ht (k) (hk : k ∈ s) (τ) (f) : HasHeightType (g k τ f) r := (hr k hk τ f).2.2
  have ha (k τ f f' x) : g k τ (f + f') x = g k τ f x + g k τ f' x := by
    simp only [g, map_add, coefficient_add, add_mul]
  have hm (k τ) (a : ℂ) (f x) : g k τ (a • f) x = a * g k τ f x := by
    simp only [g, map_smul, coefficient_smul, mul_assoc]
  obtain ⟨F, he⟩ := transform_linear m s d g (fun k h τ f => (hr k h τ f).1)
    (fun k h τ f => (hr k h τ f).2.1) ha hm
  let L := fun τ f v => ∑ k ∈ s, d k * J k τ f v
  have decay (N : ℕ) : ∃ β : Seminorm ℂ T, Continuous β ∧ ∀ τ f u,
      spectralCutoff i (L τ f) b.val u =
        ∑ k ∈ s, d k * spectralCutoff i (J k τ f) b.val u ∧
      ‖spectralCutoff i (L τ f) b.val u‖ * (1 + (m τ : ℝ) + ‖u‖) ^ N ≤ β f := by
    obtain ⟨α, hα, H⟩ := hbound N
    have H' : ∀ k ∈ s, ∀ τ f v, ‖J k τ f v‖ * (1 + ‖(m τ : ℝ)‖) ^ N *
        (1 + ‖v‖) ^ N ≤ α k f := by
      intro k hk τ f v
      rw [Real.norm_of_nonneg (m τ).coe_nonneg]
      exact H k hk τ f v
    obtain ⟨β, hβ, _, h⟩ := (heightDecay E B T ℝ ι κ i b N).2 s d (fun τ => (m τ : ℝ))
      (fun k τ f => ⇑(J k τ f)) α hα (fun k _ τ f => (J k τ f).continuous) H'
    refine ⟨β, hβ, fun τ f u => ⟨(h τ f u).2.1, ?_⟩⟩
    simpa only [Real.norm_of_nonneg (m τ).coe_nonneg] using (h τ f u).2.2.2
  have axis (f τ) (u : E) : F f τ (axisPoint (n := n) u) = spectralCutoff i (L τ f) b.val u := by
    obtain ⟨_, _, h⟩ := decay 0
    refine (he f τ (axisPoint u)).trans (Eq.trans ?_ (h τ f u).1.symm)
    apply Finset.sum_congr rfl
    intro k hk
    rw [cutoff_of_schwartz p i hp b (J k τ f) u]
    exact congrArg (d k * ·) ((ht k hk τ f).2.1 u)
  refine ⟨r, F, ⟨?_, ?_, ?_⟩, he, axis⟩
  · intro f τ
    change Differentiable ℂ (fun w : Parameter n => F f τ w)
    simp_rw [he]
    apply Differentiable.fun_sum
    intro k hk
    exact ((ht k hk τ f).1.comp (coords n).differentiable).const_mul (d k)
  · intro f τ N _
    change SliceBound r N (fun w : Parameter n => F f τ w)
    simp_rw [he]
    exact slice_sum s d r N (fun k w => heightLaplace (g k τ f) (WithLp.ofLp w))
      (fun k hk => type_slice r.property (ht k hk τ f) N)
  · intro N _
    obtain ⟨β, hβ, h⟩ := decay N
    apply lift_axis m F N β hβ
    intro τ f u
    exact le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖ * (1 + (m τ : ℝ) + ‖u‖) ^ N)
      (axis f τ u))) (h τ f u).2

end Langlands.Stabilization.Local.WeightedReal

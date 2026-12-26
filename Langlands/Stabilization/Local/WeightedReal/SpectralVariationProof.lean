import Langlands.Stabilization.Local.WeightedReal.SpectralVariation
import Langlands.LinearAlgebra.GMFamilySmoothDivision
import Langlands.LinearAlgebra.GMFamilyGenericDisplacement
import Langlands.LinearAlgebra.GMFamilySmoothExtension

/-! # Removing spectral poles along a regular direction -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Subtract the constant term, then divide smoothly by the second coordinate. -/
theorem smooth_remainder {f : V × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : V × ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ v t, f (v,t) - f (v,0) = (t : ℂ) * g (v,t) := by
  let l := ContinuousLinearMap.snd ℝ V ℝ
  have hn : l ≠ 0 := by
    intro he
    have h : l (0, 1) = 0 := by rw [he]; rfl
    exact one_ne_zero h
  have hg : ContDiff ℝ ∞ (fun x : V × ℝ => f x - f (x.1,0)) :=
    hf.sub (hf.comp (contDiff_fst.prodMk contDiff_const))
  obtain ⟨g, hgd, he⟩ := smooth_factor_hyperplanes {()} (fun _ => l) (fun _ _ => hn)
    (by simp) hg (by
      rintro _ _ ⟨v,t⟩ (h : t = 0)
      simp [h])
  refine ⟨fun x => Complex.I * g x, contDiff_const.mul hgd, fun v t => ?_⟩
  simpa only [Finset.prod_singleton, imaginaryFactor, show l (v,t) = t from rfl,
    mul_assoc, mul_left_comm] using he (v,t)

/-- A smooth function interpolates every finite limit of the quotient, even
if at some other parameters the quotient has a pole. -/
theorem smooth_finite_part (n : ℕ) {f : V × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ ∀ v z,
      Tendsto (fun t : ℝ => f (v,t) / (t : ℂ) ^ n) (𝓝[≠] 0) (𝓝 z) → g v = z := by
  have ht (g : V × ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (v : V) :
      Tendsto (fun t : ℝ => g (v,t)) (𝓝[≠] 0) (𝓝 (g (v,0))) := by
    have hp : Continuous (fun t : ℝ => (v,t)) := continuous_const.prodMk continuous_id
    exact (hg.continuous.comp hp).continuousWithinAt
  induction n generalizing f with
  | zero =>
    refine ⟨fun v => f (v,0), hf.comp (contDiff_id.prodMk contDiff_const), fun v z hz => ?_⟩
    simp only [pow_zero, div_one] at hz
    exact tendsto_nhds_unique (ht f hf v) hz
  | succ n ih =>
    obtain ⟨r, hr, he⟩ := smooth_remainder hf
    obtain ⟨g, hg, hg'⟩ := ih hr
    refine ⟨g, hg, fun v z hz => hg' v z ?_⟩
    have hzero : Tendsto (fun t : ℝ => (t : ℂ) ^ (n+1)) (𝓝[≠] 0) (𝓝 0) := by
      have hpow : Continuous (fun t : ℝ => (t : ℂ) ^ (n+1)) := by fun_prop
      simpa only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero n)] using
        (hpow.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
    have hv : f (v,0) = 0 := by
      have hu := hz.mul hzero
      rw [mul_zero] at hu
      refine tendsto_nhds_unique (ht f hf v) (hu.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht'))
    refine hz.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'
    have hv' := he v t
    rw [hv, sub_zero] at hv'
    rw [hv', pow_succ', mul_div_mul_left _ _ ht0]

variable {W : Type*}

/-- Clear a finite set of pole orders on one regular line. -/
theorem smooth_ray_limits {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (f : ι → V × ℝ → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    {l : Filter W} (ray : ℝ → W) (ht : Tendsto ray (𝓝[≠] 0) l) (c : V → W → ℂ)
    (he : ∀ v, ∀ t : ℝ, c v (ray t) = ∑ i ∈ s, f i (v,t) / (t : ℂ) ^ n i) :
    l.NeBot ∧ ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧
      ∀ v z, Tendsto (c v) l (𝓝 z) → g v = z := by
  let N := s.sup n
  let F : V × ℝ → ℂ := fun x => ∑ i ∈ s, f i x * (x.2 : ℂ) ^ (N - n i)
  have hF : ContDiff ℝ ∞ F := by
    apply ContDiff.sum
    intro i hi
    exact (hf i hi).mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow _)
  obtain ⟨g, hg, hg'⟩ := smooth_finite_part N hF
  refine ⟨ht.neBot, g, hg, fun v z hz => hg' v z ((hz.comp ht).congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change c v (ray t) = F (v,t) / (t : ℂ) ^ N
  rw [he v t]
  unfold F
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : n i ≤ N := Finset.le_sup hi
  have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'
  rw [div_eq_div_iff (pow_ne_zero _ hne) (pow_ne_zero _ hne), mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

lemma theta_scale_param (S : Finset E) (Λ : StrongDual ℝ a) (t : ℝ) :
    theta a S (t • Λ) =
      (t : ℂ) ^ Fintype.card (simpleRoots a S) * theta a S Λ := by
  unfold theta thetaOf
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_left_comm Complex.I (t : ℂ), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

lemma thetaHat_scale_param (S : Finset E) (Λ : StrongDual ℝ a) (t : ℝ) :
    thetaHat S (t • Λ) =
      (t : ℂ) ^ Fintype.card (simpleRoots a S) * thetaHat S Λ := by
  unfold thetaHat
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_left_comm Complex.I (t : ℂ), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

omit [FiniteDimensional ℝ E] in
private lemma along_line {f : V → StrongDual ℝ a → ℂ}
    (hf : ContDiff ℝ ∞ (fun x : V × StrongDual ℝ a => f x.1 x.2)) (Λ : StrongDual ℝ a) :
    ContDiff ℝ ∞ (fun x : V × ℝ => f x.1 (x.2 • Λ)) := by
  let L : ℝ →L[ℝ] StrongDual ℝ a := ContinuousLinearMap.toSpanSingleton ℝ Λ
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  have hh := hL.comp (show ContDiff ℝ ∞ (Prod.snd : V × ℝ → ℝ) from contDiff_snd)
  have hp := (show ContDiff ℝ ∞ (Prod.fst : V × ℝ → V) from contDiff_fst).prodMk hh
  have hd := hf.comp hp
  simp only [Function.comp_def, L, ContinuousLinearMap.toSpanSingleton_apply] at hd
  exact hd

private theorem regular_line (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    ∃ Λ : StrongDual ℝ a, ∀ t : ℝ, t ≠ 0 → t • Λ ∈ weightRegular R a := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨w, hw⟩ := (ae_offWalls ha).exists
  refine ⟨dualParam R a w, fun t ht P hP => ?_⟩
  rw [theta_scale_param]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht))
    (theta_ne_zero_of_offWalls hR ha (Finset.Subset.refl _) hP hw)

private theorem cM_expansion (R : Finset E) (a : Submodule ℝ E)
    (c : Finset E → StrongDual ℝ a → ℂ) (Λ : StrongDual ℝ a) (t : ℝ) :
    cM R a c (t • Λ) = ∑ S ∈ parabolics R a,
      c S (t • Λ) * (theta a S Λ)⁻¹ / (t : ℂ) ^ Fintype.card (simpleRoots a S) := by
  unfold cM
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [theta_scale_param, mul_inv_rev, ← mul_assoc, div_eq_mul_inv]

private theorem cM_along {c : V → Finset E → StrongDual ℝ a → ℂ}
    {S : Finset E} (hc : ContDiff ℝ ∞ (fun x : V × StrongDual ℝ a => c x.1 S x.2))
    (Λ : StrongDual ℝ a) :
    ContDiff ℝ ∞ (fun x : V × ℝ => c x.1 S (x.2 • Λ) * (theta a S Λ)⁻¹) := by
  exact (along_line (f := fun v => c v S) hc Λ).mul contDiff_const

omit [FiniteDimensional ℝ E] in
private theorem regular_ray {U : Set (StrongDual ℝ a)} (Λ : StrongDual ℝ a)
    (hw : ∀ t : ℝ, t ≠ 0 → t • Λ ∈ U) :
    Tendsto (fun t : ℝ => t • Λ) (𝓝[≠] 0) (𝓝[U] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, eventually_mem_nhdsWithin.mono (fun t ht => hw t ht)⟩
  have h : Continuous (fun t : ℝ => t • Λ) := continuous_id.smul continuous_const
  simpa only [zero_smul] using (h.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto

private theorem cM_ray (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c : V → Finset E → StrongDual ℝ a → ℂ}
    (hc : ∀ S ∈ parabolics R a, ContDiff ℝ ∞ (fun x : V × StrongDual ℝ a => c x.1 S x.2)) :
    (𝓝[weightRegular R a] 0).NeBot ∧
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ ∀ v z,
      Tendsto (cM R a (c v)) (𝓝[weightRegular R a] 0) (𝓝 z) → g v = z := by
  obtain ⟨Λ, hline⟩ := regular_line hR ha
  let f := fun (S : Finset E) (x : V × ℝ) => c x.1 S (x.2 • Λ) * (theta a S Λ)⁻¹
  have hf (S) (hS : S ∈ parabolics R a) : ContDiff ℝ ∞ (f S) := by
    exact cM_along (c := c) (S := S) (hc S hS) Λ
  let n := fun S => Fintype.card (simpleRoots a S)
  have he (v : V) (t : ℝ) :
      cM R a (c v) (t • Λ) = ∑ S ∈ parabolics R a, f S (v,t) / (t : ℂ) ^ n S := by
    exact cM_expansion R a (c v) Λ t
  exact smooth_ray_limits (parabolics R a) n f hf _ (regular_ray Λ hline) (fun v => cM R a (c v)) he

theorem smooth_cM_zero (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c : V → Finset E → StrongDual ℝ a → ℂ}
    (hc : ∀ S ∈ parabolics R a, ContDiff ℝ ∞ (fun x : V × StrongDual ℝ a => c x.1 S x.2)) :
    (𝓝[weightRegular R a] 0).NeBot ∧
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ ∀ v, IsFamily R a (c v) →
      Tendsto (cM R a (c v)) (𝓝[weightRegular R a] 0) (𝓝 (g v)) ∧
      familyZeroValue R a (c v) = g v := by
  obtain ⟨hne, g, hg, hg'⟩ := cM_ray hR ha (c := c) hc
  refine ⟨hne, g, hg, fun v hv => ?_⟩
  obtain ⟨u, hu, hu'⟩ := smoothExtension R a hR ha (c v) hv
  have hl : Tendsto (cM R a (c v)) (𝓝[weightRegular R a] 0) (𝓝 (u 0)) := by
    refine (hu.continuous.continuousWithinAt (x := 0) (s := weightRegular R a)).tendsto.congr' ?_
    exact eventually_mem_nhdsWithin.mono fun x hx => hu' x hx
  rw [hg' v _ hl]
  refine ⟨hl, ?_⟩
  unfold familyZeroValue
  exact hl.limUnder_eq

lemma restrictParam_scale (b : Submodule ℝ E) (Λ : StrongDual ℝ a) (t : ℝ) :
    restrictParam a b (t • Λ) = t • restrictParam a b Λ := rfl

lemma paramProj_scale (b : Submodule ℝ E) (Λ : StrongDual ℝ a) (t : ℝ) :
    paramProj a b (t • Λ) = t • paramProj a b Λ := rfl

theorem primeRegular_scale {Q : Finset E} {Λ : StrongDual ℝ a}
    (hΛ : Λ ∈ primeRegular R a Q) (t : ℝ) (ht : t ≠ 0) : t • Λ ∈ primeRegular R a Q := by
  intro S hS
  obtain ⟨hu, hv⟩ := hΛ S hS
  have hn := Complex.ofReal_ne_zero.mpr ht
  rw [restrictParam_scale, restrictParam_scale, thetaHat_scale_param, theta_scale_param]
  exact ⟨mul_ne_zero (pow_ne_zero _ hn) hu, mul_ne_zero (pow_ne_zero _ hn) hv⟩

theorem famRestrict_smooth_line {c : V → Finset E → StrongDual ℝ a → ℂ}
    (hc : ∀ S ∈ parabolics R a, ContDiff ℝ ∞ (fun x : V × StrongDual ℝ a => c x.1 S x.2))
    (S : Finset E) (Λ : StrongDual ℝ a) :
    ContDiff ℝ ∞ (fun x : V × ℝ => famRestrict R a (c x.1) S (x.2 • Λ)) := by
  unfold famRestrict
  by_cases h : ∃ P ∈ parabolics R a, S ⊆ P
  · simp only [dite_eq_left h, paramProj_scale]
    exact along_line (f := fun v => c v h.choose) (hc h.choose h.choose_spec.1) _
  · simp only [dite_eq_right h]
    exact contDiff_const

private def primeDegree (R : Finset E) (a : Submodule ℝ E) (Q S : Finset E) : ℕ :=
  Fintype.card (simpleRoots (faceSpace R a Q) (Q ∩ leviRoots R S)) +
  Fintype.card (simpleRoots (faceSpace R a S) S)

private def primeNumerator (R : Finset E) (a : Submodule ℝ E)
    (c : V → Finset E → StrongDual ℝ a → ℂ) (Q : Finset E) (Λ : StrongDual ℝ a) (S : Finset E)
    (x : V × ℝ) : ℂ :=
  (-1 : ℂ) ^ (Module.finrank ℝ (faceSpace R a Q) - Module.finrank ℝ (faceSpace R a S)) *
    famRestrict R a (c x.1) S (x.2 • Λ) *
    (thetaHat (Q ∩ leviRoots R S) (restrictParam a (faceSpace R a Q) Λ))⁻¹ *
    (theta (faceSpace R a S) S (restrictParam a (faceSpace R a S) Λ))⁻¹

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem prime_expansion (R : Finset E) (a : Submodule ℝ E)
    (c : V → Finset E → StrongDual ℝ a → ℂ) (Q : Finset E) (Λ : StrongDual ℝ a) (v : V) (t : ℝ) :
    dPrime R a (c v) Q (t • Λ) =
      ∑ S ∈ (faces R a).filter (· ⊆ Q), primeNumerator R a c Q Λ S (v,t) /
        (t : ℂ) ^ primeDegree R a Q S := by
  have h (x y z u : ℂ) (m n : ℕ) :
      x * (u ^ m * y)⁻¹ * (u ^ n * z)⁻¹ = x * y⁻¹ * z⁻¹ / u ^ (m+n) := by
    rw [pow_add, div_eq_mul_inv, mul_inv_rev, mul_inv_rev, mul_inv_rev]
    ring
  unfold dPrime
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold primeNumerator primeDegree
  rw [restrictParam_scale, restrictParam_scale, thetaHat_scale_param, theta_scale_param]
  exact h _ _ _ _ _ _

theorem smooth_dPrime_zero {c : V → Finset E → StrongDual ℝ a → ℂ}
    (hc : ∀ S ∈ parabolics R a, ContDiff ℝ ∞ (fun x : V × StrongDual ℝ a => c x.1 S x.2))
    (Q : Finset E) (hQ : (primeRegular R a Q).Nonempty) :
    (𝓝[primeRegular R a Q] 0).NeBot ∧
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ ∀ v z,
      Tendsto (dPrime R a (c v) Q) (𝓝[primeRegular R a Q] 0) (𝓝 z) →
      comparisonPrime R a (c v) Q = g v ∧ g v = z := by
  obtain ⟨Λ,hΛ⟩ := hQ
  let s := (faces R a).filter (· ⊆ Q)
  have hf : ∀ S ∈ s, ContDiff ℝ ∞ (primeNumerator R a c Q Λ S) := by
    intro S _
    unfold primeNumerator
    exact ((contDiff_const.mul (famRestrict_smooth_line (c := c) hc S Λ)).mul
      contDiff_const).mul contDiff_const
  obtain ⟨hne, g, hg, hg'⟩ := smooth_ray_limits s (primeDegree R a Q)
    (primeNumerator R a c Q Λ) hf _ (regular_ray Λ (primeRegular_scale hΛ))
    (fun v => dPrime R a (c v) Q) (prime_expansion R a c Q Λ)
  refine ⟨hne, g, hg, fun v z hz => ⟨?_, hg' v z hz⟩⟩
  unfold comparisonPrime
  exact hz.limUnder_eq.trans (hg' v z hz).symm

end Langlands.Stabilization.Local.WeightedReal

namespace Langlands.Stabilization.Local.WeightedReal

/-- Smooth dependence of the ordinary and prime spectral values on the
parameter, with the binders in the order of `SpectralVariationStatement`. -/
theorem spectralVariation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Finset E) (a : Submodule ℝ E) (c : V → Finset E → StrongDual ℝ a → ℂ) :
    SpectralVariationStatement R a c := by
  intro hc
  exact ⟨fun hR ha => smooth_cM_zero hR ha (c := c) hc, smooth_dPrime_zero (c := c) hc⟩

end Langlands.Stabilization.Local.WeightedReal

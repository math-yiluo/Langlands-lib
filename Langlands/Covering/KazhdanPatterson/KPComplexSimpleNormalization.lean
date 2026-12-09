import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergence
import Langlands.Covering.KazhdanPatterson.KPComplexSimplePolar

/-! # Holomorphy of the normalized complex simple-reflection integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean Set
open scoped Matrix.Norms.Operator

/-- The gamma argument for the restriction of the root character to the `n`-th power
coroot. The angular order and the complex exponent both scale by `n`. -/
def complexSimpleGammaArgument (n : ℕ) (d : ℤ) (u : ℂ) : ℂ :=
  (n : ℂ) * (u + (d.natAbs : ℂ) / 2)

private theorem complexSimpleGammaArgument_differentiable (n : ℕ) (d : ℤ) :
    Differentiable ℂ (complexSimpleGammaArgument n d) :=
  (differentiable_id.add_const _).const_mul _

private theorem den_gammaComplex_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    gammaComplex.denominator z ≠ 0 := by
  intro hp
  obtain ⟨m, hm⟩ := (gammaComplex_isPole z).mp hp
  rw [hm, Complex.neg_re, Complex.natCast_re] at hz
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hz

private theorem complexSimpleGammaArgument_succ_re_pos {n : ℕ} (d : ℤ) {u : ℂ}
    (hu : -1 < (n : ℝ) * u.re) :
    0 < (1 + complexSimpleGammaArgument n d u).re := by
  simp only [complexSimpleGammaArgument, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.div_ofNat_re]
  have hnonneg : 0 ≤ (n : ℝ) * ((d.natAbs : ℝ) / 2) := by positivity
  linarith

private theorem mem_complexSimpleRegion {r : ℕ} {i j : Fin r} (hj : (j : ℕ) = i + 1)
    {s : Fin r → ℂ} (hs : 0 < (s i - s j).re) :
    s ∈ kpComplexIntertwiningRegion (Equiv.swap i j) := by
  intro a b hab hba
  have hp : (a, b) ∈ reversedPairs (simpleReflection i j) :=
    (mem_reversedPairs_of_lt hab).2 hba
  rcases (mem_reversedPairs_simpleReflection hj.symm).mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using hs
  · have hh : (j : ℕ) < i := by simpa only [ha, hb, Fin.lt_def] using hab
    omega

private theorem differentiable_complexSeriesCharacter {r : ℕ} (k : Fin r → ℤ)
    (σ : Equiv.Perm (Fin r)) (a : Fin r → ℂˣ) :
    Differentiable ℂ (fun s : Fin r → ℂ =>
      principalSeriesCharacter ℂ r (kpComplexCharacterFamily (k ∘ σ) (s ∘ σ)) a) := by
  let f (b : Fin r) (s : Fin r → ℂ) :=
    kpComplexCharacterFamily (k ∘ σ) (s ∘ σ) b (a b) *
      ((‖(a b : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^
        (((r : ℂ) - 1) / 2 - ((b : ℕ) : ℂ))
  have hf (b : Fin r) : Differentiable ℂ (f b) := by
    simp only [f, SimpleFiber.kpComplexCharacterFamily_apply, kpComplexCharacter, Function.comp_apply]
    have hbase : ((‖(a b : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (a b).ne_zero)
    simp_rw [Complex.cpow_def_of_ne_zero hbase]
    have he : Differentiable ℂ (fun s : Fin r → ℂ =>
        Complex.log ((‖(a b : ℂ)‖ ^ 2 : ℝ) : ℂ) * s (σ b)) :=
      (differentiable_apply (σ b)).const_mul _
    exact (he.cexp.const_mul _).mul_const _
  change Differentiable ℂ (fun s => ∏ b, f b s)
  intro s
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := f)
    (fun b _ => (hf b s).hasFDerivAt)).differentiableAt

/-- At any argument the normalized complex simple-reflection integral of a flat family has
a holomorphic continuation to the strip `n * Re(s i - s j) > -1`. On the convergence
half-plane it satisfies the identity with the two shifted reciprocal gamma factors. -/
def KPComplexSimpleNormalizationStatement : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ {r : ℕ} {k : Fin r → ℤ} {F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ},
      IsKPComplexFlatFamily k F →
      ∀ {i j : Fin r}, (j : ℕ) = i + 1 → ∀ g : GeneralLinear r ℂ,
        ∃ N : (Fin r → ℂ) → ℂ,
          DifferentiableOn ℂ N {s | -1 < (n : ℝ) * (s i - s j).re} ∧
          ∀ s : Fin r → ℂ, 0 < (s i - s j).re →
            gammaComplex.denominator (1 + complexSimpleGammaArgument n (k j - k i) (s i - s j)) *
              N s =
            gammaComplex.denominator (complexSimpleGammaArgument n (k j - k i) (s i - s j)) *
              kpComplexIntertwiningIntegral (Equiv.swap i j) (F s) g

/-- The normalized simple integral, with its value for coincident angular and radial
parameters in the two coordinates of the simple root. -/
def KPComplexSimpleNormalizationWithDivisorStatement : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ {r : ℕ} {k : Fin r → ℤ} {F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ},
      IsKPComplexFlatFamily k F →
      ∀ {i j : Fin r}, (j : ℕ) = i + 1 → ∀ g : GeneralLinear r ℂ,
        ∃ N : (Fin r → ℂ) → ℂ,
          DifferentiableOn ℂ N {s | -1 < (n : ℝ) * (s i - s j).re} ∧
          (∀ s : Fin r → ℂ, 0 < (s i - s j).re →
            gammaComplex.denominator (1 + complexSimpleGammaArgument n (k j - k i) (s i - s j)) *
              N s =
            gammaComplex.denominator (complexSimpleGammaArgument n (k j - k i) (s i - s j)) *
              kpComplexIntertwiningIntegral (Equiv.swap i j) (F s) g) ∧
          (∀ s, k i = k j → s i = s j → N s = (n : ℂ) * (-1 : ℂ) ^ (k i) * F s g)

theorem kpComplexSimpleNormalizationWithDivisor : KPComplexSimpleNormalizationWithDivisorStatement := by
  intro n hn r k F hF i j hj g
  obtain ⟨a, v, κ, hκ, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  let d := k j - k i
  let A := complexPolarAmplitude i.val (by omega) (F 0) κ
  let δ : (Fin r → ℂ) → ℂ := fun s => s i - s j
  let D : Set (Fin r → ℂ) := {s | -1 < (n : ℝ) * (δ s).re}
  let H : (Fin r → ℂ) → ℂ := fun s =>
    gammaComplex.denominator (1 + complexSimpleGammaArgument n d (δ s))
  let B : (Fin r → ℂ) → ℂ := fun s =>
    principalSeriesCharacter ℂ r
      (kpComplexCharacterFamily (k ∘ (Equiv.swap i j).symm) (s ∘ (Equiv.swap i j).symm)) a
  let C : ℂ := 2 * (-1 : ℂ) ^ (k i)
  have hA := complexPolarAmplitude_regularity i.val (by omega) (hF.1 0).1 κ
  obtain ⟨R, hR, hRval, hR0⟩ :=
    kpComplexPolarMellinContinuation_with_value n d A hA.1.continuousOn hA.2
  have hδ : Differentiable ℂ δ := (differentiable_apply i).sub (differentiable_apply j)
  have hB : Differentiable ℂ B := differentiable_complexSeriesCharacter k _ a
  have hH : Differentiable ℂ H :=
    gammaComplex.entire.comp
      (((complexSimpleGammaArgument_differentiable n d).comp hδ).const_add 1)
  have hHne (s : Fin r → ℂ) (hs : s ∈ D) : H s ≠ 0 :=
    den_gammaComplex_ne_zero_of_re_pos (complexSimpleGammaArgument_succ_re_pos d hs)
  have hD : MapsTo δ D {u | -1 < u.re} := by
    intro s hs
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    change -1 < (n : ℝ) * (δ s).re at hs
    change -1 < (δ s).re
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h (zero_le_one.trans hn')
    linarith
  have hRD : DifferentiableOn ℂ (fun s => R (δ s)) D :=
    hR.comp hδ.differentiableOn hD
  have hQ : DifferentiableOn ℂ (fun s => R (δ s) / H s) D := by
    simp only [div_eq_mul_inv]
    exact hRD.mul (hH.differentiableOn.inv hHne)
  refine ⟨fun s => B s * (C * (R (δ s) / H s)),
    hB.differentiableOn.mul (hQ.const_mul C), ?_, ?_⟩
  · intro s hs
    have hsD : s ∈ D := by
      change -1 < (n : ℝ) * (s i - s j).re
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      linarith [mul_pos hn' hs]
    have hCov := kpComplexIntertwiningIntegral_mem_principalSeries
      (mem_complexSimpleRegion hj hs) (hF.1 s)
    calc
      H s * (B s * (C * (R (δ s) / H s))) =
          B s * (C * (R (δ s) / H s * H s)) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ (hHne s hsD), hRval _ hs, hCov.2 a v κ, kpComplexSimplePolar hF hj s hκ hs]
        change B s * (C * (gammaComplex.denominator (complexSimpleGammaArgument n d (δ s)) * _)) =
          gammaComplex.denominator (complexSimpleGammaArgument n d (δ s)) * (B s * (C * _))
        ring
  · intro s hk hs
    have hd0 : d = 0 := sub_eq_zero.mpr hk.symm
    have hδ0 : δ s = 0 := sub_eq_zero.mpr hs
    have hΓ : gammaComplex.denominator 1 = (Real.pi : ℂ) := by
      change (Complex.Gammaℂ 1)⁻¹ = _
      rw [Complex.Gammaℂ_one, one_div, inv_inv]
    have hH0 : H s = (Real.pi : ℂ) := by
      simpa only [H, hδ0, hd0, complexSimpleGammaArgument, Int.natAbs_zero, Nat.cast_zero,
        zero_div, add_zero, mul_zero] using hΓ
    have hDisk : complexDiskCompact 0 = 1 := by
      apply Units.ext
      rw [complexDiskCompact_val, Units.val_one]
      ext l m
      fin_cases l <;> fin_cases m <;> simp [complexDiskMatrix]
    have hA0 : A 0 = F 0 κ := by
      simp [A, complexPolarAmplitude, hDisk]
    have hswap {β : Type} (f : Fin r → β) (h : f i = f j) :
        f ∘ (Equiv.swap i j).symm = f := by
      funext l
      simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs with hi hj'
      · rw [hi, h]
      · rw [hj', h]
      · rfl
    have hFval : F s (Iwasawa.diagonalUnits a * (v : GeneralLinear r ℂ) * κ) =
        B s * F 0 κ := by
      rw [(hF.1 s).2 a v κ, hF.2 s 0 κ hκ]
      simp only [B, hswap k hk, hswap s hs]
    change B s * (C * (R (δ s) / H s)) = _
    rw [hδ0, hR0 hd0, hH0, hA0, hFval]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    dsimp only [C]
    field_simp [hπ]
    ring

theorem kpComplexSimpleNormalization : KPComplexSimpleNormalizationStatement := by
  intro n hn r k F hF i j hj g
  obtain ⟨N, hN, hval, _⟩ := kpComplexSimpleNormalizationWithDivisor n hn hF hj g
  exact ⟨N, hN, hval⟩

end Langlands.KazhdanPatterson

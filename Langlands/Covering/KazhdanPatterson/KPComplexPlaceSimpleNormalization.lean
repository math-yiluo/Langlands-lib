import Langlands.Covering.KazhdanPatterson.KPComplexPlaceRootWeights
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleNormalization

/-! # Normalization of a simple intertwiner at a split complex place -/

noncomputable section

set_option autoImplicit false

open NumberField MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean
open scoped Classical NNReal

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsComplex)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsComplex hv
local notation "V" => (Fin r → ℂ)
local notation "M" => kpPowerCenterPreimage D c

/-- The integrand of a standard intertwiner supported at a split complex place. -/
def kpComplexPlaceIntertwiningIntegrand (s : GeneralLinear r ℂ →* E)
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (g : E) (x : InversionRoot w → ℂ) : ℂ :=
  f (s ((GeneralLinear.permutation r ℂ w)⁻¹ *
      ((inversionCoordinates (F := ℂ) w).symm x).val) * g)

private theorem mem_complexPlaceSimpleRegion {i j : Fin r} (hij : j.val = i.val + 1)
    {z : V} (hz : 0 < (z i - z j).re) : z ∈ kpComplexIntertwiningRegion (Equiv.swap i j) := by
  intro a b hab hba
  have hp : (a, b) ∈ reversedPairs (simpleReflection i j) :=
    (mem_reversedPairs_of_lt hab).2 hba
  rcases (mem_reversedPairs_simpleReflection hij.symm).mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [ha, hb] using hz
  · have hh : j.val < i.val := by simpa only [ha, hb, Fin.lt_def] using hab
    omega

/-- The real exponent of a complex Hecke root character equals the covering degree
times the corresponding gap of the adelic inducing exponent. -/
theorem kpComplexRootExponent_re {η : M →* ℂˣ} {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c η l) {i j : Fin r} (hij : i ≠ j)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D c η i j χ)
    {d : ComplexCharacterData} (hd : IsComplexCharacterPresentation hv (χ.infiniteComponent v) d) :
    d.exponent.re = (n : ℝ) * (l i - l j) := by
  let z : ℂˣ := Units.mk0 2 two_ne_zero
  let x : (InfiniteCompletion K v)ˣ :=
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm.toMonoidHom z
  have hz : ‖(z : ℂ)‖ = 2 := by norm_num [z]
  have hx : Units.map (Pᵥ).ringEquiv.toMonoidHom x = z :=
    Units.ext ((Pᵥ).ringEquiv.apply_symm_apply (z : ℂ))
  have hpol := hd x
  change d.character (Units.map (Pᵥ).ringEquiv.toMonoidHom x) =
    χ.onIdeles ((Pᵥ).unitIdele z) at hpol
  rw [hx] at hpol
  have hchar : (d.character z : ℂ) = kpComplexCharacter d.weight d.exponent z := by
    rw [d.character_eq, kpComplexCharacter, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.cpow_mul_ofReal_nonneg (norm_nonneg (z : ℂ)), Real.rpow_two]
  have hnorm : ((IdeleAbsoluteValue.full K ((Pᵥ).unitIdele z) : ℝ≥0) : ℝ) = 2 ^ 2 := by
    change ((IdeleAbsoluteValue.full K (infiniteIdeleInclusion K v x) : ℝ≥0) : ℝ) = _
    rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hv.mult_eq_two]
    change ‖(Pᵥ).ringEquiv.symm (z : ℂ)‖ ^ 2 = _
    rw [(Pᵥ).isometry_ringEquiv_symm.norm_map_of_map_zero (map_zero _) (z : ℂ), hz]
  have h := hχ.norm_onIdeles hl hij ((Pᵥ).unitIdele z)
  rw [← hpol, hchar, norm_kpComplexCharacter, hz, hnorm, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have heq := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp h
  norm_num at heq
  linarith

variable [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (η : kpPowerCenterPreimage D c →* ℂˣ)

/-- For a lifted split complex factor, a simple-reflection integral in the adelic flat
family is absolutely convergent at positive real root gap and has a holomorphic
normalization on the strip for that root. The two reciprocal factors are those of
the actual complex component of the Hecke root character. -/
def KPComplexPlaceSimpleNormalizationStatement : Prop :=
  (∀ a : A, a ^ n = 1) → Continuous η →
    ∀ (s : GeneralLinear r ℂ →* E) (_hs : ∀ x, p (s x) = (Pᵥ).inclusion r x),
      Continuous s → ∀ {i j : Fin r}, j.val = i.val + 1 →
      ∀ {l : Fin r → ℝ}, IsKPEisensteinExponent D c η l →
      ∀ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c η i j χ →
      ∃ d : ComplexCharacterData, IsComplexCharacterPresentation hv (χ.infiniteComponent v) d ∧
        ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
          (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
            (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν)) →
          ∀ g : E, ∃ N : V → ℂ,
            let gap := fun ν : V => (l i + (ν i).re) - (l j + (ν j).re)
            let w := Equiv.swap i j
            DifferentiableOn ℂ N {ν | -1 < (n : ℝ) * gap ν} ∧
              ∀ ν : V, 0 < gap ν →
                let I := kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g
                let μ := kpComplexCoordinateMeasure (InversionRoot w)
                Integrable I μ ∧
                  d.lFactor.denominator (1 + n * (ν i - ν j)) * N ν =
                    d.lFactor.denominator (n * (ν i - ν j)) * ∫ x, I x ∂μ

set_option maxHeartbeats 1300000 in
theorem kpComplexPlaceSimpleNormalization : KPComplexPlaceSimpleNormalizationStatement D c hv U η := by
  intro hA hη s hs hsc i j hij l hl χ hχ
  have hne : i ≠ j := by
    intro h
    subst j
    omega
  obtain ⟨k, e, hdiag, hflat⟩ := kpComplexPlaceFlatRestriction D c hv U η hA hη s hs hsc
  obtain ⟨d, hd, hweight, hexp⟩ := kpComplexPlaceRootWeights D c hv hA s hs η k e hdiag i j χ hχ
  have hreal := kpComplexRootExponent_re D c hv hl hne hχ hd
  have he : (e i - e j).re = l i - l j := by
    rw [hexp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hreal
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) hreal
  refine ⟨d, hd, ?_⟩
  intro f hf hind g
  let a := (Pᵥ).component (p g)
  let g₀ := (s a)⁻¹ * g
  have hg₀ : (Pᵥ).component (p g₀) = 1 := by
    simp only [g₀, map_mul, map_inv, hs, ArchimedeanPlaceModel.component_inclusion, a, inv_mul_cancel]
  have hg : s a * g₀ = g := by simp [g₀]
  let z (ν : V) := ν + e
  let B (ν : V) := borelIwasawaHeightCharacter ν (p g₀)
  let F := kpComplexPlaceFlatFamily D s g₀ e f
  let w := Equiv.swap i j
  have hF : IsKPComplexFlatFamily k F := hflat f hf hind g₀ hg₀
  have hgap (ν : V) : (z ν i - z ν j).re = (l i + (ν i).re) - (l j + (ν j).re) := by
    simp only [z, Pi.add_apply, Complex.sub_re, Complex.add_re]
    rw [Complex.sub_re] at he
    linarith
  have harg (ν : V) :
      complexSimpleGammaArgument n (k j - k i) (z ν i - z ν j) =
        n * (ν i - ν j) + (d.exponent + (d.weight.natAbs : ℂ) / 2) := by
    rw [complexSimpleGammaArgument, hweight, hexp, Int.natAbs_mul, Int.natAbs_natCast,
      ← neg_sub (k i) (k j), Int.natAbs_neg]
    push_cast
    simp only [z, Pi.add_apply]
    ring
  have hB : Differentiable ℂ B :=
    Complex.differentiable_exp.comp
      (Differentiable.fun_sum fun t _ => (differentiable_apply t).const_mul _)
  have hLift (ν : V) (x : InversionRoot w → ℂ) :
      B ν * F (z ν) ((GeneralLinear.permutation r ℂ w)⁻¹ *
          ((inversionCoordinates (F := ℂ) w).symm x).val * a) =
        kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g x := by
    simp only [F, B, kpComplexPlaceFlatFamily, z, add_sub_cancel_right,
      kpComplexPlaceIntertwiningIntegrand, map_mul, mul_assoc, hg]
    have hneB : borelIwasawaHeightCharacter ν (p g₀) ≠ 0 := Complex.exp_ne_zero _
    rw [← mul_assoc, mul_inv_cancel₀ hneB, one_mul]
  obtain ⟨H, hH, hHval⟩ := kpComplexSimpleNormalization n (NeZero.pos n) hF hij a
  have hz : Differentiable ℂ z := differentiable_id.add_const _
  refine ⟨fun ν => B ν * H (z ν), hB.differentiableOn.mul
    (hH.comp hz.differentiableOn (fun ν hν => by simpa only [Set.mem_ofPred_eq, hgap] using hν)),
    ?_⟩
  intro ν hν
  have hpos : 0 < (z ν i - z ν j).re := by rwa [hgap]
  have hint := integrable_kpComplexIntertwiningIntegrand (mem_complexPlaceSimpleRegion hij hpos)
    (hF.1 (z ν)) a
  refine ⟨(hint.const_mul (B ν)).congr (Filter.Eventually.of_forall (hLift ν)), ?_⟩
  have hI :
      (∫ x, kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g x
        ∂kpComplexCoordinateMeasure (InversionRoot w)) =
        B ν * kpComplexIntertwiningIntegral w (F (z ν)) a := by
    simp_rw [← hLift ν, integral_const_mul, kpComplexIntertwiningIntegral]
  change d.lFactor.denominator (1 + n * (ν i - ν j)) * (B ν * H (z ν)) = _
  rw [hI]
  have hc := hHval (z ν) hpos
  rw [harg, ← add_assoc] at hc
  change d.lFactor.denominator (1 + n * (ν i - ν j)) * H (z ν) =
    d.lFactor.denominator (n * (ν i - ν j)) * kpComplexIntertwiningIntegral w (F (z ν)) a at hc
  rw [mul_left_comm _ (B ν), hc, mul_left_comm (B ν)]

end Langlands.KazhdanPatterson

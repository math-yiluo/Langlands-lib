import Langlands.Covering.KazhdanPatterson.KPComplexPlaceSimpleNormalization
import Langlands.Covering.KazhdanPatterson.KPComplexRightJetNormalization

/-! # The adelic complex simple integral with a varying right argument -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace Langlands.KazhdanPatterson

open NumberField Set _root_.MeasureTheory TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.ComplexSwapJacquet (chart)
open scoped Classical Manifold Matrix.Norms.Operator

universe u w

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
  {σ : RationalGL K r →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsComplex hv
local notation "V" => (Fin r → ℂ)
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "Jet" => compactTestJetSpace (F := ℂ)

omit [NeZero n] [TopologicalSpace E] in
private theorem integral_complexPlaceSimple (s : GeneralLinear r ℂ →* E)
    {i j : Fin r} (hij : j.val = i.val + 1) (F : E → ℂ) (g : E) :
    (∫ x, kpComplexPlaceIntertwiningIntegrand D s (Equiv.swap i j) F g x
      ∂kpComplexCoordinateMeasure (InversionRoot (Equiv.swap i j))) =
      2 * ∫ t : ℂ, F (s (chart i j hij t) * g) := by
  let := SimpleStages.rootUnique hij
  let e := (MeasurableEquiv.funUnique (InversionRoot (Equiv.swap i j)) ℂ).symm
  have he : MeasurePreserving e complexStandardMeasure.measure
      (kpComplexCoordinateMeasure (InversionRoot (Equiv.swap i j))) := by
    rw [kpComplexCoordinateMeasure]
    convert (measurePreserving_funUnique complexStandardMeasure.measure
      (InversionRoot (Equiv.swap i j))).symm _
  have hcomp (t : ℂ) : e t = fun _ => t := by
    funext x
    simp [e, MeasurableEquiv.funUnique_symm_apply, uniqueElim_const]
  rw [← he.integral_comp']
  simp only [kpComplexPlaceIntertwiningIntegrand, hcomp,
    SimpleStages.permutation_swap_inv_mul hij]
  rw [SimpleStages.complexStandardMeasure_measure, Langlands.LocalFactor.ComplexTate.measure,
    integral_smul_measure]
  norm_num [smul_eq_mul]

/-- In the split complex place of an adelic cover, the simple integral divided by the
local Hecke factor extends in operator norm on nested compact jets. The angle jet
uses the signed phase from the diagonal weights of the inducing character. -/
def KPComplexPlaceRightJetNormalizationStatement : Prop :=
  (∀ a : A, a ^ n = 1) → Continuous ω →
  ∀ (s : GeneralLinear r ℂ →* E), (∀ x, p (s x) = (Pᵥ).inclusion r x) →
    Continuous s → ∀ {i j : Fin r} (hij : j.val = i.val + 1) (χ : HeckeCharacter K),
    IsKPRootPowerHeckeCharacter D c ω i j χ →
    ∃ (k : Fin r → ℤ) (d : ComplexCharacterData),
      IsComplexCharacterPresentation hv (χ.infiniteComponent v) d ∧
      d.weight = (n : ℤ) * (k i - k j) ∧
      ∀ (Ka : Compacts (ℝ × ℝ)) (Kx : Compacts X) (qa qx : ℕ), 2 < qa →
        let u (ν : V) := d.exponent / (n : ℂ) + (ν i - ν j)
        ∃ B : ℂ → compactTestJetSpace (F := Jet Kx qx) Ka qa →L[ℂ] Jet Kx qx,
          DifferentiableOn ℂ B {z | -1 < z.re} ∧
          ∀ (ν : V) (F : E → ℂ), IsArchimedeanSmooth p F →
            IsBorelInducedLaw p U M hM (kpEisensteinTwist D c ν ω) F →
            ∀ (g : X → E) (η : X → ℂ)
              (J : compactTestJetSpace (F := Jet Kx qx) Ka qa),
              (∀ a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi, ∀ y,
                nestedCompactTestJetEval (F := ℂ) Ka Kx qa qx (a, y) J =
                  (-1 : ℂ) ^ (k i) * polarPhase (k j - k i) a.2 *
                    (η y * F (s (ComplexBlock.block i.val (by omega)
                      (complexDiskAngleCompact a)) * g y))) →
              0 < (u ν).re → ∀ y,
                compactTestJetEval Kx qx y (B (u ν) J) =
                  d.lFactor.denominator ((n : ℂ) * (ν i - ν j)) *
                    (η y * ∫ x, kpComplexPlaceIntertwiningIntegrand D s (Equiv.swap i j) F (g y) x
                      ∂kpComplexCoordinateMeasure (InversionRoot (Equiv.swap i j)))

theorem kpComplexPlaceRightJetNormalization :
    KPComplexPlaceRightJetNormalizationStatement (X := X) D c hv U ω := by
  intro hA hω s hs hsc i j hij χ hχ
  obtain ⟨k, e, hdiag, hflat⟩ := kpComplexPlaceFlatRestriction D c hv U ω hA hω s hs hsc
  obtain ⟨d, hd, hweight, hexp⟩ :=
    kpComplexPlaceRootWeights D c hv hA s hs ω k e hdiag i j χ hχ
  refine ⟨k, d, hd, hweight, ?_⟩
  intro Ka Kx qa qx hqa u
  obtain ⟨B, hB, hval⟩ := kpComplexRightJetNormalization (X := X)
    n r k hij Ka Kx qa qx hqa
  refine ⟨fun z => (2 : ℂ) • B z, hB.const_smul (2 : ℂ), ?_⟩
  intro ν F hFs hF g η J hJ hu y
  let f := flatBorelFamily p F (-ν)
  let hT := kpPowerCenterPreimage_le_borelTorusPreimage D c
  have htw (μ : V) : ω * borelTorusTwist hT μ = kpEisensteinTwist D c μ ω := by
    ext m
    rw [MonoidHom.mul_apply, Units.val_mul,
      borelTorusTwist_apply hT μ (kpPowerCenterCoordinates_spec D c m).symm,
      kpEisensteinTwist_apply]
  rw [← htw ν] at hF
  have hf : IsBorelInducedLaw p U M hM ω f := isBorelInducedLaw_flatBorelFamily_neg U hM hT hF
  have hfamily (μ : V) : IsBorelInducedLaw p U M hM (kpEisensteinTwist D c μ ω)
      (flatBorelFamily p f μ) := by
    rw [← htw μ]
    exact isBorelInducedLaw_of_isFlatBorelFamily U hM hT hf
      (isFlatBorelFamily_flatBorelFamily p f) μ
  have hrec : flatBorelFamily p f ν = F := by
    funext x
    simp only [f, flatBorelFamily, ← mul_assoc, ← borelHeightCharacter_add, add_neg_cancel,
      borelHeightCharacter_zero, one_mul]
  let a (y : X) := (Pᵥ).component (p (g y))
  let g₀ (y : X) := (s (a y))⁻¹ * g y
  have hg₀ (y : X) : (Pᵥ).component (p (g₀ y)) = 1 := by
    simp only [g₀, map_mul, map_inv, hs, ArchimedeanPlaceModel.component_inclusion, a,
      inv_mul_cancel]
  have hg (y : X) : s (a y) * g₀ y = g y := by simp [g₀]
  let z := ν + e
  let G (y : X) (x : GeneralLinear r ℂ) := η y * F (s x * g y)
  have hG (y : X) : G y ∈ principalSeries ℂ r (kpComplexCharacterFamily k z) := by
    let L := kpComplexPlaceFlatFamily D s (g₀ y) e f z
    have hL : L ∈ principalSeries ℂ r (kpComplexCharacterFamily k z) :=
      (hflat f (hFs.flatBorelFamily (-ν)) hfamily (g₀ y) (hg₀ y)).1 z
    have hLa : (fun x => L (x * a y)) ∈ principalSeries ℂ r (kpComplexCharacterFamily k z) :=
      ⟨hL.1.comp (contMDiff_id.mul contMDiff_const), fun t b x => by
        simpa only [mul_assoc] using hL.2 t b (x * a y)⟩
    let H := borelIwasawaHeightCharacter ν (p (g₀ y))
    have hH : H ≠ 0 := Complex.exp_ne_zero _
    have heq : G y = (η y * H) • (fun x => L (x * a y)) := by
      funext x
      change η y * F (s x * g y) = (η y * H) * L (x * a y)
      simp only [L, kpComplexPlaceFlatFamily, z, add_sub_cancel_right, hrec, map_mul,
        mul_assoc, hg]
      change η y * F (s x * g y) = η y * (H * (H⁻¹ * F (s x * g y)))
      rw [← mul_assoc H, mul_inv_cancel₀ hH, one_mul]
    rw [heq]
    exact (principalSeries ℂ r (kpComplexCharacterFamily k z)).smul_mem _ hLa
  have hu' : u ν = z i - z j := by
    dsimp [u, z]
    rw [hexp, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    ring
  have harg :
      (n : ℂ) * (z i - z j + ((k j - k i).natAbs : ℂ) / 2) =
        (n : ℂ) * (ν i - ν j) + (d.exponent + (d.weight.natAbs : ℂ) / 2) := by
    rw [hweight, Int.natAbs_mul, Int.natAbs_natCast, ← neg_sub (k i) (k j), Int.natAbs_neg,
      hexp]
    push_cast
    simp only [z, Pi.add_apply]
    ring
  have h := hval z G hG J hJ (by rw [← hu']; exact hu) y
  change compactTestJetEval Kx qx y (B (z i - z j) J) =
    gammaComplex.denominator ((n : ℂ) * (z i - z j + ((k j - k i).natAbs : ℂ) / 2)) *
      ∫ t : ℂ, G y (chart i j hij t) at h
  rw [harg] at h
  change compactTestJetEval Kx qx y (B (z i - z j) J) =
    d.lFactor.denominator ((n : ℂ) * (ν i - ν j)) * ∫ t : ℂ, G y (chart i j hij t) at h
  change compactTestJetEval Kx qx y (((2 : ℂ) • B (u ν)) J) = _
  rw [smul_apply, map_smul, smul_eq_mul, hu', h,
    integral_complexPlaceSimple D s hij F (g y)]
  simp_rw [G, integral_const_mul]
  ring

end Langlands.KazhdanPatterson

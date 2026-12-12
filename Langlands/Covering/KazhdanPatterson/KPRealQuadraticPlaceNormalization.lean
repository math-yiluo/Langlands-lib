import Langlands.Covering.KazhdanPatterson.KPRealPlaceSimpleNormalization
import Langlands.Covering.KazhdanPatterson.KPRealOppositeFlatSlice

/-! # The real quadratic Tate normalization on a rotation slice -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField Set _root_.MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open scoped Classical Real

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {m : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) 2) (m + 1)) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ) {i j : Fin (m + 1)}

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin (m + 1) → ℂ)

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
/-- The shift in the real Tate denominator is just the character exponent
for a quadratic root power character. -/
theorem kpRealQuadraticRootTateDenominator (hA : ∀ a : A, a ^ 2 = 1)
    {ω : M →* ℂˣ} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ)
    (ν : V) (s : ℂ) :
    (dᵥ).lFactor.denominator (s + 2 * (ν i - ν j)) =
      gammaReal.denominator (s + 2 * ((dᵥ).exponent / 2 + (ν i - ν j))) := by
  rw [RealCharacterData.lFactor, realTateL, ReciprocalEntire.denominator_shift,
    kpRealRootParity_eq_zero_of_degree_two hv χ D c rfl hA hχ]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero]
  congr 1
  ring

omit [IsTopologicalGroup D.cocycle.Extension] in
private theorem rootLift_eq_of_block
    (hA : ∀ a : A, a ^ 2 = 1) (hij : j.val = i.val + 1) {x : ℝ → E}
    (hxproj : ∀ t, p (x t) = (P).inclusion (m + 1)
      (Matrix.GeneralLinearGroup.transvection i j (by omega) t))
    (hx : ∀ t, ∃ (b e : ℕ) (h : b + e = m + 1) (y : AdelicBlockUnipotent K b e),
      x t = U.lift h y) (t : ℝ) :
    x t = kpRealPlaceSimpleRootLift D hv hA hij.symm t := by
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  have hn : 0 < (2 : ℕ) := by decide
  let L := borelUnipotentSplitting hc hk hn hsurj
  have hL : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hc hk hsurj
  obtain ⟨b, e, h, y, heq⟩ := hx t
  change x t = L.val ((P).upperUnipotentInclusion (kpRealSimpleRoot hij.symm t))
  rw [heq, ← hL h y]
  congr 1
  apply Subtype.ext
  change blockUnipotent h (Multiplicative.toAdd y) =
    (P).inclusion (m + 1) (kpRealSimpleRoot hij.symm t).val
  rw [← U.isUnipotentLift h]
  change p (U.lift h y) = _
  rw [← heq, hxproj]
  exact congrArg ((P).inclusion (m + 1)) (Units.ext rfl)

/-- Scalar local normalizations of the quadratic real-place integral give
local normalizations on any rotation slice with a signed swap representative,
after pulling back the parameter and removing the base-point height. -/
def KPRealQuadraticPlaceNormalizationStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots 2 K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ 2 = 1),
  ∀ (hij : j.val = i.val + 1) {ω : M →* ℂˣ}, IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (k x : ℝ → E) (δ : ℝ) (d : Fin (m + 1) → ℝˣ),
    p (k (π / 2 + δ)) = (P).inclusion (m + 1)
      (permutation (m + 1) ℝ (Equiv.swap i j) * Iwasawa.diagonalUnits d) →
    (∀ t, p (x t) = (P).inclusion (m + 1) (Matrix.GeneralLinearGroup.transvection i j (by omega) t)) →
    (∀ t, ∃ (b e : ℕ) (h : b + e = m + 1) (y : AdelicBlockUnipotent K b e), x t = U.lift h y) →
  ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
    (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν)) →
  ∀ (g : E) (z : ℂ → V), Differentiable ℂ z →
    (∀ u, (dᵥ).exponent / 2 + (z u i - z u j) = u) →
    ∃ N : ℂ → E → ℂ,
      IsKPRealRotationLocalNormalization k x δ (fun u => kpRealRotationFlatFamily p f g (z u)) N g

set_option maxHeartbeats 650000 in
theorem kpRealQuadraticPlaceNormalization :
    KPRealQuadraticPlaceNormalizationStatement D c hv χ U (i := i) (j := j) := by
  intro hζ hp hA hij ω hχ k x δ d hw hxproj hx f hf hind g z hzd hz
  have hx_eq := rootLift_eq_of_block D hv U hA hij hxproj hx
  have hN (y : E) := kpRealPlaceSimpleNormalization D c hv χ U ω
    hζ hp hA hij hχ f hf hind d (k (π / 2 + δ)) y hw
  choose N hNd hNval using hN
  let B (u : ℂ) : ℂ := borelIwasawaHeightCharacter (z u) (p g)
  have hB (u : ℂ) : B u ≠ 0 := Complex.exp_ne_zero _
  have hBd : Differentiable ℂ B := by
    obtain ⟨β, hβ⟩ := exists_isBorelIwasawaDiagonal (p g)
    simpa only [B, Function.comp_def, borelIwasawaHeightCharacter_eq_borelHeightCharacter _ hβ] using
      (differentiable_borelHeightCharacter β).comp hzd
  refine ⟨fun u y => (B u)⁻¹ * N y (z u), fun t => ⟨?_, ?_⟩⟩
  · refine (hBd.differentiableOn.inv (fun u _ => hB u)).mul
      ((hNd (k t * g)).comp hzd.differentiableOn ?_)
    intro u hu
    change -(1 / 2 : ℝ) < u.re at hu
    simpa only [mem_ofPred_eq, Nat.cast_ofNat, hz u] using (show -1 < (2 : ℝ) * u.re by linarith)
  · intro u hu
    have hden (s : ℂ) :
        (dᵥ).lFactor.denominator (s + 2 * (z u i - z u j)) =
          gammaReal.denominator (s + 2 * u) := by
      rw [kpRealQuadraticRootTateDenominator D c hv χ hA hχ, hz u]
    have hval := hNval (k t * g) (z u) (by simpa only [Nat.cast_ofNat, hz u] using
      (show 0 < u.re by linarith))
    have hden₀ := hden 0
    simp only [zero_add] at hden₀
    simp only [Nat.cast_ofNat, hden 1, hden₀] at hval
    simp only [kpRealRotationFlatFamily, integral_const_mul, hx_eq]
    rw [mul_left_comm _ (B u)⁻¹, hval]
    ring

end Langlands.KazhdanPatterson

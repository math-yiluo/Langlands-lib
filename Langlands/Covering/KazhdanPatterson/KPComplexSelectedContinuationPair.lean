import Langlands.Covering.KazhdanPatterson.KPComplexSelectedLocalContinuation
import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.KPRealCorootWeights
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationGenuineCharacter

/-! # The simple inverse at a split complex place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Global hiding InfinitePlace
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open _root_.MeasureTheory
open scoped Classical RestrictedProduct NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n m : ℕ} [NeZero n]
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1) {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsComplex)
  (S : Finset (FinitePlace K)) {i j : Fin (m + 1)} (hij : i.val + 1 = j.val)

private local instance (s : FinitePlace K) :
    MeasurableSpace (FiniteCompletion K s) := borel _

private local instance (s : NumberField.InfinitePlace K) :
    MeasurableSpace s.Completion := borel _

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "G" => GeneralLinear r ℂ
local notation "V" => (Fin r → ℂ)
local notation "w" => simpleReflection i j
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => (Sum.inr ⟨v₀, hv⟩ : ArchimedeanPlaceIndex K)
local notation "v∞" => (Sum.inr v₀ : KTheory.NumberFieldPlace K)
local notation "qS" => kpSelectedInfiniteCoverPlace S v₀
local notation "P" => ArchimedeanPlaceModel.ofIsComplex hv
local notation "C₀" => (D.localCocycle v∞).Extension
local notation "L" => D.RestrictedLocalCovers
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "height" => kpLocalHeightCharacter D

set_option quotPrecheck true

variable (C : (D.localCocycle (Sum.inr v₀)).Extension ≃* A × GeneralLinear (m + 1) ℂ)
  (hC : ∀ y, (C y).2 = Matrix.GeneralLinearGroup.map
    (ArchimedeanPlaceModel.ofIsComplex hv).ringEquiv.toRingHom y.right)
  (ε : A →* ℂˣ)

private theorem complexInclusion_height_iwasawa (ν : V) (a : Fin r → ℂˣ)
    (u : upperUnipotent r ℂ) {κ : G} (hκ : κ ∈ unitaryCompact ℂ r) :
    borelIwasawaHeightCharacter ν ((P).inclusion r (Iwasawa.diagonalUnits a * u.val * κ)) =
      ∏ l, ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ν l := by
  let t (l : Fin r) : Ideles K := (P).unitIdele (a l)
  let d := GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t
  have hu := (P).inclusion_mem_upperUnipotent u.property
  have hdiag : IsBorelIwasawaDiagonal
      ((P).inclusion r (Iwasawa.diagonalUnits a * u.val * κ)) t := by
    refine ⟨d * (P).inclusion r u.val, (P).inclusion r κ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [map_mul, map_mul, (P).inclusion_diagonalUnits]
      rfl
    · exact mul_mem (diagonalMatrixUnits_mem_upperTriangularSubgroup t)
        ((upperUnipotent_le_upperTriangular r (Adeles K)) hu)
    · exact (P).inclusion_mem_standardCompact hκ
    · intro l
      change (Matrix.diagonal (fun l => (t l : Adeles K)) *
        ((P).inclusion r u.val).val) l l = _
      rw [Matrix.diagonal_mul, ((mem_upperUnipotent_iff r (Adeles K) _).mp hu).2 l, mul_one]
  rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter ν hdiag]
  refine Finset.prod_congr rfl fun l _ => ?_
  congr 2
  change ((IdeleAbsoluteValue.full K (infiniteIdeleInclusion K v₀
    (Units.map (P).ringEquiv.symm.toMonoidHom (a l))) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hv.mult_eq_two]
  exact congrArg (· ^ (2 : ℕ))
    ((P).isometry_ringEquiv_symm.norm_map_of_map_zero (map_zero _) _)

include hC in
private theorem complexFlatExtension_height {k : Fin r → ℤ} {s : V} {f : G → ℂ}
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
      (unitaryCompact ℂ r)) (ν θ : V) (y : C₀) :
    kpComplexFlatExtension f (s + (θ - ν)) (C y).2 =
      height (θ - ν) v∞ y * f (C y).2 := by
  obtain ⟨a, u, κ, hκ, harg⟩ :=
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary (C y).2
  have hheight : height (θ - ν) v∞ y = ∏ l, ((‖(a l : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (θ - ν) l := by
    change borelIwasawaHeightCharacter (θ - ν) (p (D.localEmbedding v∞ y)) = _
    let b := kpSelectedArchimedeanEmbedding q D y
    have hproj : p (D.localEmbedding v∞ y) = (P).inclusion r (C y).2 := calc
      _ = (P).inclusion r ((P).coveredFactorProjection p b) :=
        ((P).inclusion_coveredFactorProjection p b).symm
      _ = _ := congrArg ((P).inclusion r)
        ((projection_kpSelectedArchimedeanEmbedding q D y).trans (hC y).symm)
    rw [hproj, harg]
    exact complexInclusion_height_iwasawa hv _ a u hκ
  have hflat := isKPComplexFlatFamily_flatExtension hf
  rw [hheight, harg, hflat.apply_add_iwasawa s (θ - ν) a u hκ,
    kpComplexFlatExtension_apply_self hf]

private theorem kpLocalHeightCharacter_add (ν θ : V) (y : C₀) :
    height (ν + θ) v∞ y = height ν v∞ y * height θ v∞ y := by
  simp only [kpLocalHeightCharacter, borelIwasawaHeightCharacter, Pi.add_apply,
    mul_add, Finset.sum_add_distrib, Complex.exp_add]

private theorem selectedContinuation_const_mul {X E Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {z : V → ℂ} {β : ℝ} {Q : ℂ → ℂ}
    {H : V → E → ℂ} {point : X → E} {J : V → X → Y → ℂ}
    (h : IsKPSelectedLocalContinuation μ z β Q H point J) (c : ℂ) :
    IsKPSelectedLocalContinuation μ z β Q (fun ν y => c * H ν y) point
      (fun ν x t => c * J ν x t) := by
  refine ⟨fun y => (h.1 y).const_mul c, fun ν hν x => ?_⟩
  obtain ⟨hm, hi, he⟩ := h.2 ν hν x
  refine ⟨hm.const_mul c, hi.const_mul c, ?_⟩
  change Q (z ν + 1) * (c * H ν (point x)) = Q (z ν) * ∫ t, c * J ν x t ∂μ
  rw [integral_const_mul, ← mul_left_comm c, he, mul_left_comm c]

private def complexWeightData (k : ℤ) : ComplexCharacterData where
  character :=
    { toFun := fun z => complexUnitsNormalize z ^ k
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, mul_zpow]
      continuous_toFun := continuous_complexUnitsNormalize.zpow k }
  weight := k
  exponent := 0
  character_eq := fun z => by
    change (↑(complexUnitsNormalize z ^ k) : ℂ) =
      ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k * (‖(z : ℂ)‖ : ℂ) ^ (2 * (0 : ℂ))
    rw [Units.val_zpow_eq_zpow_val, complexUnitsNormalize_apply, mul_zero, Complex.cpow_zero, mul_one]

/-- In split complex coordinates, the forward continuation and the continuation of its
untwisted value satisfy the selected integral comparisons and the inverse scale identity. -/
def KPComplexSelectedContinuationPairStatement (_hij : i.val + 1 = j.val) : Prop :=
  (∀ y, (C y).2 = Matrix.GeneralLinearGroup.map (P).ringEquiv.toRingHom y.right) →
  ∀ (μ : ∀ s : S, Measure (FiniteCompletion K s.val)) (a : L),
    (C (a v∞)).2 = (permutation r ℂ w)⁻¹ →
    ∀ (k : Fin r → ℤ) (e : V) (d : ComplexCharacterData),
      d.weight = (n : ℤ) * (k i - k j) → d.exponent = (n : ℂ) * (e i - e j) →
      ∃ U : Set V, IsOpen U ∧ Dense U ∧
        ∀ (F : V → G → ℂ), IsKPComplexFlatFamily k F →
          (∃ s, F s ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
            (unitaryCompact ℂ r)) →
          ∀ (φ : C₀ → ℂ),
            (∀ ν y, height ν v∞ y * φ y = (ε (C y).1 : ℂ) * F (ν + e) (C y).2) →
            ∃ H : V → C₀ → ℂ,
              IsKPSelectedLocalContinuation
                (kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
                gap d.exponent.re d.lFactor.denominator H (fun x : L => x v∞)
                (fun ν x => kpAdjacentSelectedLocalKernel D hA S ν w a x qS φ) ∧
              ∀ ν ∈ U, -1 < d.exponent.re + (gap ν).re → d.exponent.re + (gap ν).re < 1 →
                let ν' := kpWeylParameter w ν
                let φ' (y : C₀) := (height ν' v∞ y)⁻¹ * H ν y
                ∃ H' : V → C₀ → ℂ,
                  IsKPSelectedLocalContinuation
                    (kpSelectedProductHaar S μ (kpSelectedCoverIndex S qS))
                    gap (-d.exponent.re) d.inverse.lFactor.denominator H' (fun x : L => x v∞)
                    (fun θ x => kpAdjacentSelectedLocalKernel D hA S θ w a⁻¹ x qS φ') ∧
                  ∀ y, H' ν' y = (n : ℂ) ^ 2 * (height ν v∞ y * φ y)

set_option maxHeartbeats 1500000 in
theorem kpComplexSelectedContinuationPair :
    KPComplexSelectedContinuationPairStatement D hA hv S C ε hij := by
  intro hC μ a ha k e d hdw hde
  let T : Fin r → ComplexCharacterData := fun l => complexWeightData (k l)
  let shift : V ≃ₜ V := Homeomorph.addRight e
  obtain ⟨U, hU, hDense, hpair⟩ :=
    kpComplexScalarContinuationPair n m (Nat.pos_of_neZero n) hij.symm T
  refine ⟨shift ⁻¹' U, hU.preimage shift.continuous,
    shift.isOpenQuotientMap.dense_preimage_iff.mpr hDense, ?_⟩
  intro F hF hfin φ hφ
  obtain ⟨H, hH, hInv⟩ := hpair F hF hfin
  refine ⟨kpComplexSelectedValue D C ε a e H,
    kpComplexSelectedLocalContinuation D hA hv S hij C ε hC μ a ha k e d hdw hde F H hH φ hφ,
    ?_⟩
  intro ν hν hlo hhi ν' φ'
  let ρ := kpWeylParameter w
  let k' := k ∘ (w).symm
  let e' := ρ e
  let s := ν + e
  have hs : s ∈ U := hν
  have hs' : ρ s = ν' + e' := rfl
  have hRe : (n : ℝ) * (s i - s j).re = d.exponent.re + (gap ν).re := by
    simp only [s, hde, Pi.add_apply, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.add_re]
    ring
  obtain ⟨hmem, B, hB, hInverse⟩ := hInv s hs (hRe.symm ▸ hlo) (hRe.symm ▸ hhi)
  have hmem' : H s ∈ kFiniteFunctions (principalSeries ℂ r
      (kpComplexCharacterFamily k' (ρ s))) (unitaryCompact ℂ r) := hmem
  have hB' : IsKPComplexSelectedContinuation n i j k' (kpComplexFlatExtension (H s)) B := hB
  have hInv' : B (ρ s) = (n : ℂ) ^ 2 • F s := hInverse
  have hb : (C ((a⁻¹) v∞)).2 = (permutation r ℂ w)⁻¹ := by
    rw [show (a⁻¹) v∞ = (a v∞)⁻¹ from rfl, map_inv, Prod.snd_inv, ha, inv_inv,
      permutation_simpleReflection_inv]
  have hdw' : d.inverse.weight = (n : ℤ) * (k' i - k' j) := by
    have hw : (Equiv.swap i j).symm = Equiv.swap i j := Equiv.swap_inv i j
    simp only [ComplexCharacterData.inverse, hdw, k', Function.comp_apply,
      simpleReflection, hw, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hde' : d.inverse.exponent = (n : ℂ) * (e' i - e' j) := by
    simp only [ComplexCharacterData.inverse, hde, e', ρ, kpWeylParameter,
      simpleReflection, Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  let cₐ : ℂ := (ε (C (a v∞)).1 : ℂ)
  let F' (t : V) (g : G) := cₐ * kpComplexFlatExtension (H s) t g
  let B' (t : V) (g : G) := cₐ * B t g
  have hscaled : IsKPComplexSelectedContinuation n i j k' F' B' := by
    unfold IsKPComplexSelectedContinuation at hB' ⊢
    exact selectedContinuation_const_mul hB' cₐ
  have hφ' (θ : V) (y : C₀) :
      height θ v∞ y * φ' y = (ε (C y).1 : ℂ) * F' (θ + e') (C y).2 := by
    have ht : θ + e' = ρ s + (θ - ν') := by rw [hs']; abel
    have hmul : height θ v∞ y = height (θ - ν') v∞ y * height ν' v∞ y := by
      convert kpLocalHeightCharacter_add D (θ - ν') ν' y using 2
      exact (sub_add_cancel θ ν').symm
    have hne : height ν' v∞ y ≠ 0 := Complex.exp_ne_zero _
    change height θ v∞ y *
        ((height ν' v∞ y)⁻¹ * ((ε (C (a v∞ * y)).1 : ℂ) * H s (C y).2)) =
      (ε (C y).1 : ℂ) * (cₐ * kpComplexFlatExtension (H s) (θ + e') (C y).2)
    rw [ht, complexFlatExtension_height D hv C hC hmem', hmul,
      mul_assoc, ← mul_assoc (height ν' v∞ y), mul_inv_cancel₀ hne, one_mul]
    simp only [cₐ, map_mul, Prod.fst_mul, Units.val_mul]
    ring
  refine ⟨kpComplexSelectedValue D C ε a⁻¹ e' B', ?_, fun y => ?_⟩
  · exact kpComplexSelectedLocalContinuation D hA hv S hij C ε hC μ a⁻¹ hb k' e'
      d.inverse hdw' hde' F' B' hscaled φ' hφ'
  · change (ε (C ((a⁻¹) v∞ * y)).1 : ℂ) * (cₐ * B (ν' + e') (C y).2) =
      (n : ℂ) ^ 2 * (height ν v∞ y * φ y)
    rw [← hs', hInv', hφ ν y]
    have hc : (ε (C ((a⁻¹) v∞ * y)).1 : ℂ) * cₐ = (ε (C y).1 : ℂ) := by
      change (ε (C ((a v∞)⁻¹ * y)).1 : ℂ) * (ε (C (a v∞)).1 : ℂ) = _
      simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, ← Units.val_mul]
      rw [mul_comm _ (ε (C (a v∞)).1), ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_assoc, hc, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end Langlands.KazhdanPatterson

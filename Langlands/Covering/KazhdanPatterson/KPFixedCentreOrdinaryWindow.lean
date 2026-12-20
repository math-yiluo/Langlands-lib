import Langlands.Covering.KazhdanPatterson.KPFixedCentreNormalizedCoefficient
import Langlands.Covering.KazhdanPatterson.DegreeWindowWeil
import Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient
import Langlands.BaseChange.CentralCharacterTwist

/-! # Compact ordinary tests with normalized central average -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands QuotientIntegration

section Window
variable {E : Type} [Group E] (o : E →* Multiplicative ℤ) {k : ℕ}
  [MeasurableSpace (Subgroup.center E)] (m : Measure (Subgroup.center E))
local notation "Z" => Subgroup.center E
local notation "W" => degreeWindow o k 0

/-- Scalar which divides by the central mass of the degree window. -/
def kpCentralWindowScale (k : ℕ) : ℂ :=
  ((degreeWindowVolume o k Z m).toReal : ℂ)⁻¹

variable [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [BorelSpace (Subgroup.center E)] [m.IsHaarMeasure]
  (ho : Continuous fun g => (o g).toAdd) (hk : 0 < k)
  (χ : Subgroup.center E →* ℂˣ) {f : E → ℂ}
  (hχ : ∀ (z : Subgroup.center E) x, f (z.val * x) = (↑(χ z)⁻¹ : ℂ) * f x)
  (hf : f 1 ≠ 0) (hc : HasCompactSupport ((degreeWindow o k 0).indicator f))

include ho hk hχ hf hc in
omit [BorelSpace (Subgroup.center E)] in
theorem kpCentralWindowScale_ne_zero : kpCentralWindowScale o m k ≠ 0 := by
  have hp := degreeWindowVolume_pos o Z m ho hk
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have ht : degreeWindowVolume o k Z m ≠ ⊤ := by
    have hb : m ((Subtype.val : Z → E) ⁻¹' tsupport ((W).indicator f)) ≠ ⊤ :=
      (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hc.isCompact).measure_lt_top.ne
    apply ne_top_of_le_ne_top hb
    apply measure_mono
    intro z hz
    apply subset_closure
    change (W).indicator f z.val ≠ 0
    rw [Set.indicator_of_mem (show z.val ∈ W from hz), ← mul_one z.val, hχ]
    exact mul_ne_zero ((χ z)⁻¹).ne_zero hf
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hp.ne' ht).ne')

include ho hk hχ hf hc in
theorem centerAverage_scaled_degreeWindow {z : Z} (hz : (o z.val).toAdd = k) (a : ℂ) :
    centerAverage m χ ((kpCentralWindowScale o m k * a) • (W).indicator f) = a • f := by
  have hne := kpCentralWindowScale_ne_zero o m ho hk χ hχ hf hc
  unfold kpCentralWindowScale at hne ⊢
  have hn : ((degreeWindowVolume o k Z m).toReal : ℂ) ≠ 0 := by
    intro h; rw [h, inv_zero] at hne; exact hne rfl
  funext x
  let S := {w : Z | w.val * x ∈ W}
  have hs : MeasurableSet S := by
    have hop : IsOpen W := (isOpen_discrete (Set.Ico 0 (0 + (k : ℤ)))).preimage ho
    exact (hop.preimage (continuous_subtype_val.mul continuous_const)).measurableSet
  let b := ((degreeWindowVolume o k Z m).toReal : ℂ)⁻¹ * a
  have he : (fun w : Z => (b • (W).indicator f) (w.val * x) * (χ w : ℂ)) =
      S.indicator (fun _ => b * f x) := by
    funext w
    by_cases hw : w.val * x ∈ W
    · rw [Set.indicator_of_mem (show w ∈ S from hw), Pi.smul_apply, smul_eq_mul,
        Set.indicator_of_mem hw, hχ, mul_assoc,
        mul_right_comm (↑(χ w)⁻¹ : ℂ) (f x), Units.inv_mul, one_mul]
    · rw [Set.indicator_of_notMem (show w ∉ S from hw), Pi.smul_apply,
        Set.indicator_of_notMem hw, smul_zero, zero_mul]
  change (∫ w : Z, (b • (W).indicator f) (w.val * x) * (χ w : ℂ) ∂m) = a * f x
  rw [he, integral_indicator_const _ hs, Complex.real_smul, measureReal_def,
    show m S = _ from measure_mul_mem_degreeWindow o Z m ho hk hz x]
  unfold b
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end Window

open BaseChange.SupercuspidalCutoff
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  centralQuotientMeasurableSpace centralQuotientBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GeneralLinear r F) V}
  {χ : Subgroup.center (GeneralLinear r F) →* ℂˣ}
local notation "G" => GeneralLinear r F
local notation "P" => G ⧸ Subgroup.center G

/-- A compact supercusp test with nonzero trace on the source and with
central average normalized for the prescribed quotient Haar measure. -/
theorem exists_kpOrdinaryWindow [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    (μ : Measure G) [μ.IsHaarMeasure] (m : Measure (Subgroup.center G)) [m.IsHaarMeasure]
    (ν : Measure P) [ν.IsHaarMeasure] (hr : 0 < r) (hi : π.IsIrreducible)
    (hsc : GeneralLinear.IsSupercuspidal π) (hπ : IsSquareIntegrable π)
    (hχ : HasCentralCharacterRep π χ) :
    ∃ l : SchwartzBruhat G, Character.distribution μ π hsc.1 l ≠ 0 ∧
      HasVanishingConstantTerms (l : G → ℂ) ∧ IsKPNormalizedCoefficient ν π (centerAverage m χ l) := by
  obtain ⟨d, hd⟩ := exists_isCentralFormalDegree F r ν π hπ hi
  obtain ⟨s, L, hL⟩ := exists_normalized_ellipticTestCoefficient_pair π hsc.1 hi
  have hs : s ≠ 0 := by intro e; rw [e, map_zero] at hL; exact zero_ne_one hL
  have hsL : L.val s ≠ 0 := by rw [hL]; exact one_ne_zero
  let ℓ := formDual π L.val χ μ hr hsc L.property s
  have hℓ : IsSmoothVector π.dual ℓ := isSmoothVector_formDual π L.val χ μ hr hsc L.property hχ s
  have hv : ℓ s ≠ 0 := by
    change form π L.val χ μ s s ≠ 0
    rw [form_self]
    exact Complex.ofReal_ne_zero.mpr (integral_selfDensity_pos π L.val χ μ hr hsc L.property s hsL).ne'
  let φ := cutoff π ℓ hr hsc hℓ s
  have hφ : Character.distribution μ π hsc.1 φ ≠ 0 := by
    obtain ⟨c,hc⟩ := exists_integratedAction_cutoff_self μ π ℓ hr hsc hi hℓ hχ
    unfold φ
    rw [distribution_cutoff_self μ π ℓ hr hsc hℓ hc hs]
    intro h0
    have e := Hecke.integratedAction_dual μ π hsc.1.1 (cutoff π ℓ hr hsc hℓ s) s ℓ
    rw [hc, h0, zero_smul, map_zero] at e
    exact integral_cutoff_formDual_ne_zero π L.val χ μ hr hsc L.property hχ s hsL e.symm
  let o : G →* Multiplicative ℤ :=
    ⟨⟨fun g => Multiplicative.ofAdd (detOrd g), congrArg Multiplicative.ofAdd detOrd_one⟩,
      fun g h => congrArg Multiplicative.ofAdd (detOrd_mul g h)⟩
  have ho : Continuous fun g => (o g).toAdd := isLocallyConstant_detOrd.continuous
  let f := coeff π ℓ s
  have hf : f 1 ≠ 0 := by simpa [f, coeff] using hv
  have hfχ (z : Subgroup.center G) (x : G) : f (z.val * x) = (↑(χ z)⁻¹ : ℂ) * f x := by
    rw [← map_inv]
    exact coeff_central_mul π ℓ hχ z s x
  have hk : HasCompactSupport ((degreeWindow o r 0).indicator f) := φ.hasCompactSupport
  let a := (d : ℂ) * star ((ℓ s)⁻¹)
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.1.ne')
    (star_ne_zero.mpr (inv_ne_zero hv))
  let b := kpCentralWindowScale o m r * a
  have hb : b ≠ 0 := mul_ne_zero (kpCentralWindowScale_ne_zero o m ho hr χ hfχ hf hk) ha
  refine ⟨b • φ, ?_, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact mul_ne_zero hb hφ
  · exact (hasVanishingConstantTerms_cutoff π ℓ hr hsc hℓ s).const_mul b
  · have he : centerAverage m χ (b • φ : SchwartzBruhat G) = a • f :=
      centerAverage_scaled_degreeWindow o m ho hr χ hfχ hf hk (z := centralUniformizerCenter)
        detOrd_centralUniformizer a
    rw [he]
    refine ⟨d, (ℓ s)⁻¹ • s, ⟨ℓ,hℓ⟩, hd, ?_, ?_⟩
    · change ℓ ((ℓ s)⁻¹ • s) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
    · funext g
      have hw : weight χ g = 1 := by
        simp [weight, weightBase, (centralCharacter_unitary_of_isSquareIntegrable F r π hi hπ χ hχ).1]
      have eq := form_rho_inv_self π L.val χ μ hr hsc L.property hχ s g
      rw [hw, Complex.ofReal_one, inv_one, one_mul] at eq
      change ℓ (π g⁻¹ s) = star (ℓ (π g s)) at eq
      change a * ℓ (π g⁻¹ s) = (d : ℂ) * star (ℓ (π g ((ℓ s)⁻¹ • s)))
      rw [eq, map_smul, map_smul, smul_eq_mul, star_mul, mul_comm (star (ℓ (π g s))), ← mul_assoc]

end Langlands.KazhdanPatterson

import Langlands.BaseChange.CyclicInductionEllipticPairing
import Langlands.BaseChange.CentralQuotientConjugation
import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof

/-! # Stabilization of elliptic orbital integrals -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Plancherel Filter _root_.Topology
open Langlands.QuotientIntegration
open scoped Classical

universe u w

section
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ) (hn : 0 < n)

local notation "G" => GeneralLinear n F
local notation "Q" => GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)
set_option maxHeartbeats 650000 in

include hn in
private theorem elliptic_integral_swap [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure Q) [ν.IsHaarMeasure] (f h : SchwartzBruhat G)
    (hf : ∀ x, f x ≠ 0 → IsRegularElliptic x) :
    (∫ x, f x * (∫ q, h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂ν) ∂μ) =
      ∫ q, ∫ x, f x * h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μ ∂ν := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have : IsClosed (Subgroup.center G : Set G) := isClosed_center
  obtain ⟨A,_,hA,_,hAB⟩ := exists_isCompact_centralConjugators F n hn (Function.support f)
    (Function.support h) (isCompact_support_schwartzBruhat f) (isCompact_support_schwartzBruhat h) hf
  let Φ := fun (x : G) (q : Q) => f x * h (Quotient.out q * x * (Quotient.out q)⁻¹)
  have hΦ : Continuous (Function.uncurry Φ) := (f.continuous.comp continuous_fst).mul
    (h.continuous.comp (continuous_centralQuotient_out_conj.comp continuous_swap))
  have hc : HasCompactSupport (Function.uncurry Φ) := by
    refine HasCompactSupport.intro ((isCompact_support_schwartzBruhat f).prod hA) ?_
    rintro ⟨x,q⟩ hp
    by_contra hne
    have hfx : f x ≠ 0 := left_ne_zero_of_mul hne
    have hhx : h (Quotient.out q * x * (Quotient.out q)⁻¹) ≠ 0 := right_ne_zero_of_mul hne
    apply hp
    refine ⟨hfx,?_⟩
    simpa only [QuotientGroup.out_eq'] using
      (hAB x hfx (Quotient.out q) 1 (by simpa only [Subgroup.coe_one, one_mul, Function.mem_support] using hhx)).1
  simp only [← integral_const_mul]
  exact integral_integral_swap_of_hasCompactSupport hΦ hc (μ := μ) (ν := ν)

include hn in
/-- On elliptically supported functions the orbital integral modulo the center
    is symmetric for the bilinear Haar pairing. -/
theorem elliptic_integral_transpose [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    letI := centralQuotientMeasurableSpace F n
    ∀ (ν : Measure Q) [ν.IsHaarMeasure] (f h : SchwartzBruhat G),
    (∀ x, f x ≠ 0 → IsRegularElliptic x) → (∀ x, h x ≠ 0 → IsRegularElliptic x) →
    (∫ x, f x * (∫ q, h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂ν) ∂μ) =
      ∫ x, h x * (∫ q, f (Quotient.out q * x * (Quotient.out q)⁻¹) ∂ν) ∂μ := by
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μ
  intro ν _ f h hf hh
  have := centralQuotient_isInvInvariant F n ν
  rw [elliptic_integral_swap F n hn μ ν f h hf, elliptic_integral_swap F n hn μ ν h f hh]
  conv_rhs => rw [← integral_inv_eq_self _ ν]
  apply integral_congr_ae
  filter_upwards with q
  induction q using QuotientGroup.induction_on with
  | H a =>
    simp only [← QuotientGroup.mk_inv, centralQuotient_out_conj, inv_inv]
    conv_rhs => rw [← integral_mul_left_eq_self _ a, ← integral_mul_right_eq_self _ a⁻¹]
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_assoc, show a⁻¹ * (a * x * a⁻¹) * a = x by group, mul_comm]

end

/-- A locally stabilizing sequence of elliptic orbital integrals with vanishing
    discrete series trace limits has zero stabilized value. -/
def CyclicInductionEllipticStabilization : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (μQ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) [μQ.IsHaarMeasure]
      (g : ℕ → SchwartzBruhat (GeneralLinear n F)),
      (∀ j x, g j x ≠ 0 → IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0) →
      (∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V)
        (hρ : IsSquareIntegrable ρ), ρ.IsIrreducible →
        Tendsto (fun j => Character.distribution μ ρ hρ.isAdmissible (g j)) atTop (𝓝 0)) →
      ∀ γ : GeneralLinear n F, IsRegularElliptic γ → (determinantOrder F n γ).toAdd = 0 →
      ∀ j₀ : ℕ, (∀ᶠ x in 𝓝 γ, ∀ j ≥ j₀,
        (∫ q, g j (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ) =
        ∫ q, g j₀ (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ) →
      (∫ q, g j₀ (Quotient.out q * γ * (Quotient.out q)⁻¹) ∂μQ) = 0

set_option maxHeartbeats 600000 in
theorem cyclicInductionEllipticStabilization : CyclicInductionEllipticStabilization.{u,w} := by
  intro F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  intro μ _ μQ _ g hg ht γ hγ hd j₀ hs
  have hZ : IsClosed (Subgroup.center (GeneralLinear n F) : Set (GeneralLinear n F)) := isClosed_center
  have : LocallyCompactSpace (Subgroup.center (GeneralLinear n F)) := hZ.locallyCompactSpace
  let μZ : Measure (Subgroup.center (GeneralLinear n F)) := Measure.haar
  let O (j : ℕ) (x : GeneralLinear n F) := ∫ q, g j (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ
  have hO : ∀ᶠ x in 𝓝 γ, O j₀ x = O j₀ γ := by
    obtain ⟨K, -, hKc, hK⟩ :=
      Hecke.TestFunction.commonCompactOpenBiInvariance (GeneralLinear n F) {g j₀} ⊤
    have hfK := hK _ (Finset.mem_singleton_self (g j₀))
    obtain ⟨U, hUo, hγU, hU⟩ := ellipticHeckeOrbitalLocalConstancy F n hn μQ γ hγ K hKc
    filter_upwards [hUo.mem_nhds hγU] with y hy
    refine hU (g j₀) ?_ (g j₀).hasCompactSupport y hy
    intro h₁ hh₁ h₂ hh₂ x
    exact (hfK.2 ⟨h₂, hh₂⟩ _).trans (hfK.1 ⟨h₁, hh₁⟩ _)
  have hD : ∀ᶠ x in 𝓝 γ, (determinantOrder F n x).toAdd = 0 := by
    rw [← hd]
    exact isLocallyConstant_determinantOrder_toAdd.eventually_eq γ
  have hE : ∀ᶠ x in 𝓝 γ, IsRegularElliptic x := (isOpen_regularElliptic F n).mem_nhds hγ
  obtain ⟨t,ht',hto,hγt⟩ := eventually_nhds_iff.mp ((hs.and hO).and (hE.and hD))
  obtain ⟨W,hWc,hWo,hγW,hWt⟩ := exists_isCompact_isClopen_subset hto hγt
  let h := Hecke.TestFunction.characteristic hWo hWc
  have hh (x) (hx : h x ≠ 0) : x ∈ W := by
    change x ∈ Function.support (Hecke.TestFunction.characteristic hWo hWc : GeneralLinear n F → ℂ) at hx
    rwa [Hecke.TestFunction.support_characteristic] at hx
  have hstar (x) : star (h x) = h x := by
    change star (W.indicator (fun _ => (1 : ℂ)) x) = W.indicator (fun _ => (1 : ℂ)) x
    by_cases hx : x ∈ W <;> simp [hx]
  have htend := cyclicInductionEllipticPairing.{u,w} F n hn μ μZ μQ g hg ht h
    (fun x hx => (ht' x (hWt (hh x hx))).2)
  have hconst : Tendsto (fun _ : ℕ => (∫ x, h x ∂μ) * O j₀ γ) atTop (𝓝 0) := by
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop j₀] with j hj
    have hconj (x : GeneralLinear n F) :
        star (∫ q, h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ) =
        ∫ q, h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ := by
      rw [Complex.star_def, ← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun _ => hstar _)
    simp only [hconj]
    rw [elliptic_integral_transpose F n hn μ μQ (g j) h (fun x hx => (hg j x hx).1)
      (fun x hx => (ht' x (hWt (hh x hx))).2.1), ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : h x = 0
    · simp [hx]
    obtain ⟨h₁,h₂⟩ := (ht' x (hWt (hh x hx))).1
    exact congrArg (h x * ·) ((h₁ j hj).trans h₂)
  have hpos : ∫ x, h x ∂μ ≠ 0 := by
    change ∫ x, W.indicator (fun _ => (1 : ℂ)) x ∂μ ≠ 0
    rw [integral_indicator_const _ hWo.isClosed.measurableSet, Measure.real, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
      (hWo.isOpen.measure_pos μ ⟨γ,hγW⟩).ne' hWc.measure_ne_top).ne'
  exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)).resolve_left hpos

end Langlands.BaseChange

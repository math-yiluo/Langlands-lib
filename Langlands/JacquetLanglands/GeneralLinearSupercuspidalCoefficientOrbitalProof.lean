import Langlands.JacquetLanglands.GeneralLinearSupercuspidalCoefficientOrbitalStatement
import Langlands.JacquetLanglands.EllipticCoefficientLocalSupport
import Langlands.JacquetLanglands.EllipticCoefficientSchur
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.Representation.CompactCoefficient.SemisimplicityProof
import Mathlib.MeasureTheory.Integral.Prod

/-! # Elliptic orbital integrals of supercuspidal coefficients on `GL_n`: proof -/

noncomputable section

set_option maxRecDepth 1600
set_option maxHeartbeats 1300000
set_option Elab.async false

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis Filter Set _root_.Topology
open EllipticCoefficient
open Langlands.BaseChange (IsCentralFormalDegree)
open Langlands.BaseChange.SupercuspidalCutoff (isLocallyConstant_coeff)

section Smearing

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F
set_option hygiene false in
local notation "Q" => G ⧸ Subgroup.center G

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Q] [BorelSpace Q]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
  (μ : Measure Q) [μ.IsHaarMeasure]

omit [MeasurableSpace Q] [BorelSpace Q] in
private theorem conjugatedTest_eq_integral
    (ν : Measure G) [ν.IsHaarMeasure] (hAdm : IsAdmissible π) (f : SchwartzBruhat G)
    (v : V) (ℓ : SmoothDual π) (a : Q → ℂ)
    (ha : ∀ x : G, a (QuotientGroup.mk x) = ℓ.val
      (π x⁻¹ (Hecke.integratedAction ν π hAdm.1 f (π x v)))) (q : Q) :
    (∫ t, f t * orbitCoefficient π v ℓ t⁻¹ q ∂ν) = a q := by
  induction q using Quotient.inductionOn with
  | h x =>
    change (∫ t, f t * orbitCoefficient π v ℓ t⁻¹ (QuotientGroup.mk x) ∂ν) =
      a (QuotientGroup.mk x)
    rw [ha]
    change _ = (ℓ.val.comp (π x⁻¹)) (Hecke.integratedAction ν π hAdm.1 f (π x v))
    rw [Hecke.integratedAction_dual]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change f t * ℓ.val (π (conjugate (QuotientGroup.mk x) t⁻¹)⁻¹ v) =
      f t * ℓ.val (π x⁻¹ (π t (π x v)))
    rw [conjugate_mk, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, π.map_mul, π.map_mul]
    rfl

private theorem integrable_smearing (hπ : IsSmooth π)
    (ν : Measure G) [ν.IsHaarMeasure] (f : SchwartzBruhat G)
    (v : V) (ℓ : SmoothDual π) {C : Set Q} (hC : IsCompact C)
    (hsupp : ∀ t : G, f t ≠ 0 → Function.support (orbitCoefficient π v ℓ t⁻¹) ⊆ C) :
    Integrable (fun p : G × Q => f p.1 * orbitCoefficient π v ℓ p.1⁻¹ p.2) (ν.prod μ) := by
  let : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let m (p : G × Q) := f p.1 * orbitCoefficient π v ℓ p.1⁻¹ p.2
  have hcoeff : Continuous (fun p : G × Q => orbitCoefficient π v ℓ p.1⁻¹ p.2) :=
    (isLocallyConstant_coeff π ℓ.val hπ v).continuous.comp continuous_conjugate_inv
  have hf : Continuous (fun p : G × Q => f p.1) := f.continuous.comp continuous_fst
  have hm : Continuous m := hf.mul hcoeff
  have hms : HasCompactSupport m := HasCompactSupport.intro (f.hasCompactSupport.prod hC)
    fun p hp => by
      by_contra hne
      have hfne : f p.1 ≠ 0 := left_ne_zero_of_mul hne
      have hone : orbitCoefficient π v ℓ p.1⁻¹ p.2 ≠ 0 := right_ne_zero_of_mul hne
      exact hp ⟨subset_tsupport _ hfne, hsupp _ hfne hone⟩
  exact hm.integrable_of_hasCompactSupport hms

private theorem exists_open_orbitIntegral_mul_trace [CharZero F]
    (hn : 0 < n) (hπ : GeneralLinear.IsSupercuspidal π) (hAdm : IsAdmissible π)
    {d : ℝ} (hd : IsCentralFormalDegree μ π d) (v : V) (ℓ : SmoothDual π)
    (γ : G) (hγ : IsRegularElliptic γ) :
    ∃ U : Set G, IsOpen U ∧ γ⁻¹ ∈ U ∧ Integrable (orbitCoefficient π v ℓ γ) μ ∧
      ∀ (ν : Measure G) [ν.IsHaarMeasure] (f : SchwartzBruhat G),
        Function.support (f : G → ℂ) ⊆ U →
        (∫ t, f t ∂ν) * (∫ q, orbitCoefficient π v ℓ γ q ∂μ) =
          (d : ℂ)⁻¹ * ℓ.val v * Character.distribution ν π hAdm f := by
  let : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨U, hU, hγU, C, hC, hUC⟩ := exists_open_eq_orbitCoefficient π v ℓ hn hπ γ hγ
  have hcoγ : Continuous (orbitCoefficient π v ℓ γ) :=
    (isLocallyConstant_coeff π ℓ.val hπ.1.1 v).continuous.comp (continuous_conjugate_at γ)
  have hcsγ : HasCompactSupport (orbitCoefficient π v ℓ γ) :=
    HasCompactSupport.intro hC fun q hq => by
      by_contra hne
      exact hq ((hUC γ hγU).1 hne)
  refine ⟨(fun g : G => g⁻¹) ⁻¹' U, hU.preimage continuous_inv,
    by simpa using hγU, hcoγ.integrable_of_hasCompactSupport hcsγ, ?_⟩
  intro ν _ f hf
  let : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  let : ν.IsMulRightInvariant := BaseChange.generalLinear_haar_rightInvariant F n ν
  obtain ⟨a, ha, hval⟩ := exists_conjugatedTestIntegral μ ν π hAdm hd f v ℓ
  let m (p : G × Q) := f p.1 * orbitCoefficient π v ℓ p.1⁻¹ p.2
  have hInt : Integrable m (ν.prod μ) :=
    integrable_smearing π μ hAdm.1 ν f v ℓ hC (fun _ ht => (hUC _ (hf ht)).1)
  have hinner (q : Q) : (∫ t, m (t, q) ∂ν) = a q :=
    conjugatedTest_eq_integral π ν hAdm f v ℓ a ha q
  have ht (t : G) : ∫ q, m (t, q) ∂μ = f t * (∫ q, orbitCoefficient π v ℓ γ q ∂μ) := by
    by_cases ht : f t = 0
    · simp only [m, ht, zero_mul, integral_zero]
    · have heq := (hUC t⁻¹ (hf ht)).2
      simp only [m, heq, integral_const_mul]
  calc
    (∫ t, f t ∂ν) * (∫ q, orbitCoefficient π v ℓ γ q ∂μ) = ∫ t, ∫ q, m (t, q) ∂μ ∂ν := by
      simp only [ht, integral_mul_const]
    _ = ∫ q, ∫ t, m (t, q) ∂ν ∂μ := integral_integral_swap hInt
    _ = _ := by simp only [hinner, hval]

end Smearing

/-- The inverse-coefficient orbital integral at a regular elliptic element is
its value at the identity times the character at the inverse, divided by the formal degree. -/
theorem generalLinearSupercuspidalCoefficientOrbital :
    GeneralLinearSupercuspidalCoefficientOrbitalStatement := by
  intro F _ _ _ _ _ n hn G Z μ _ V _ _ π hπ hIrr hsc d hd γ hγ
  classical
  let : T2Space G := LocalFieldTopology.generalLinear_t2Space F n
  let : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let : TotallyDisconnectedSpace G :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let : MeasurableSpace (G ⧸ Z) := centralQuotientMeasurableSpace F n
  let : BorelSpace (G ⧸ Z) := centralQuotientBorelSpace F n
  let : π.IsIrreducible := hIrr
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨l, hl, -, hlv⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    π hπ.isAdmissible.1 ⊥ (a := v₀) (by
      change v₀ ∉ (⊥ : Submodule ℂ V)
      simpa only [Submodule.mem_bot] using hv₀)
  let ℓ₀ : SmoothDual π := ⟨l, hl⟩
  let c₀ := (d : ℂ)⁻¹ * ℓ₀.val v₀
  have hc₀ : c₀ ≠ 0 := mul_ne_zero
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hd.1.ne')) hlv
  let θ := (∫ q, orbitCoefficient π v₀ ℓ₀ γ q ∂μ) / c₀
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨U, hU, hγU, -, htrace⟩ :=
    exists_open_orbitIntegral_mul_trace π μ hn hsc hπ.isAdmissible hd v₀ ℓ₀ γ hγ
  have hformula (ν : Measure G) [ν.IsHaarMeasure] (f : SchwartzBruhat G)
      (hf : Function.support (f : G → ℂ) ⊆ U) :
      Character.distribution ν π hπ.isAdmissible f = θ * ∫ y, f y ∂ν := by
    have hcθ : c₀ * θ = ∫ q, orbitCoefficient π v₀ ℓ₀ γ q ∂μ := by
      dsimp only [θ]
      rw [mul_comm, div_mul_cancel₀ _ hc₀]
    apply mul_left_cancel₀ hc₀
    calc
      c₀ * Character.distribution ν π hπ.isAdmissible f = _ := (htrace ν f hf).symm
      _ = c₀ * (θ * ∫ y, f y ∂ν) := by rw [← mul_assoc, hcθ, mul_comm]
  have hθ : HasCharacterValue π hπ.isAdmissible γ⁻¹ θ :=
    fun ν _ => ⟨U, hU, hγU, hformula ν⟩
  refine ⟨θ, hθ, fun v ℓ => ?_⟩
  obtain ⟨W, hW, hγW, hInt, hWtrace⟩ :=
    exists_open_orbitIntegral_mul_trace π μ hn hsc hπ.isAdmissible hd v ℓ γ hγ
  refine ⟨orbitCoefficient π v ℓ γ, fun _ => rfl, hInt, ?_⟩
  let ν : Measure G := Measure.haar
  obtain ⟨K, hKc, hKo, hγK, hKW⟩ := exists_isCompact_isClopen_subset (hU.inter hW) ⟨hγU, hγW⟩
  let f := Hecke.TestFunction.characteristic hKo hKc
  have hf : Function.support (f : G → ℂ) = K := Hecke.TestFunction.support_characteristic hKo hKc
  have hνK : (∫ y, f y ∂ν) ≠ 0 := by
    change (∫ y, K.indicator (fun _ => (1 : ℂ)) y ∂ν) ≠ 0
    rw [integral_indicator_const _ hKo.1.measurableSet, Measure.real, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos (hKo.2.measure_pos ν ⟨_, hγK⟩).ne' hKc.measure_lt_top.ne).ne'
  have hWf : Function.support (f : G → ℂ) ⊆ W := hf ▸ hKW.trans Set.inter_subset_right
  have hUf : Function.support (f : G → ℂ) ⊆ U := hf ▸ hKW.trans Set.inter_subset_left
  apply mul_left_cancel₀ hνK
  rw [hWtrace ν f hWf, hformula ν f hUf]
  ring

end Langlands.JacquetLanglands

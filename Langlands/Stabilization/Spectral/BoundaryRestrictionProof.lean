import Langlands.Stabilization.Spectral.BoundaryRestriction
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationProof
import Langlands.Global.AdelicInducedInnerProductNormOne

/-! # Restriction to the norm-one Levi without a compactness assumption -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate ENNReal NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis
open Langlands.Global.InducedInnerProductSesquilinear Langlands.Global.InducedInnerProductGram
open Langlands.Global.InducedInnerProductCoordinates Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre hiding rationalSubgroup
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => rationalNormOneSubgroup F M
local notation "hΓ" => isDiscrete_rationalNormOneSubgroup F M
local notation "dm" => Measure.restrict (Measure.haar : Measure M₁) (LeftCosetSpace.fundamentalDomain Γ hΓ)
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "dY" => Measure.prod dm dk
local notation "j" => (fun m => map F X.P G X.p (map F M X.P X.l m))
local notation "B" => Lp ℂ 2 dY
local notation "Δ" => AdelicGroupPoints.rationalSubgroup F M
local notation "dQ" => LeftCosetSpace.discreteQuotientMeasure Δ (isDiscrete_rationalSubgroup F M) X.μM
local notation "Kφ" => kernel X.p X.l X.e X.β

private theorem boundary_continuous {φ : A → ℂ} (hφ : Continuous φ) :
    Continuous (X.boundaryRestriction φ) :=
  hφ.comp (((map F X.P G X.p).continuous.comp ((map F M X.P X.l).continuous.comp
    (continuous_subtype_val.comp continuous_fst))).mul (continuous_subtype_val.comp continuous_snd))

/-- Factoring the positive split coordinates before integrating in the compact
variable gives the same nonzero factor for every compact translate. -/
private theorem boundary_kernel {x : X.Space} {φ : A → ℂ} (hφ : X.IsSection x φ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ k : D.K,
      (∫⁻ q : RationalQuotient F M, ‖Kφ φ φ k.val q.out‖ₑ ∂dQ) =
        C * ∫⁻ m : M₁, ‖X.boundaryRestriction φ (m, k)‖ₑ ^ 2 ∂dm := by
  have hM := X.r.isCompatible.levi.isConnectedReductive
  have hi := canonical_characterRestrict_injective F M centralSplitTorusCharacter hM
  have := canonical_finiteIndex F M hM
  obtain ⟨I, hIfin, ⟨e₀⟩⟩ := (isSplitComponent_canonicalComponent F M).1.1.1
  let := Fintype.ofFinite I
  let T := canonicalTorus F M
  let Ac := canonicalComponent F M
  have hc : IsCentral Ac := (isSplitComponent_canonicalComponent F M).1.2
  let ν := normalizedPositiveHaarMeasure F M T Ac hi I e₀ hc
  let b (a : intrinsicSubgroup F T) : ℝ :=
    X.β (parameterCoordinates F X.P X.e (characterLog F X.P (map F M X.P X.l
      (positivePointMap F M T Ac a))))
  have hb : Continuous b := X.hβ.1.comp ((continuous_parameterCoordinates F X.P X.e).comp
    ((continuous_characterLog F X.P).comp ((map F M X.P X.l).continuous.comp
      (positivePointMap F M T Ac).continuous)))
  have hbpos : 0 < ∫ a, b a ∂ν := integral_positive_weight_pos X.l X.e T Ac hi I e₀
    X.r.isCompatible.levi hc X.hβ.2.2.2
  have hb0 : (∫⁻ a, ‖b a‖ₑ ∂ν) ≠ 0 :=
    ((enorm_pos.mpr hbpos.ne').trans_le (enorm_integral_le_lintegral_enorm b)).ne'
  let c := Measure.haarScalarFactor X.μM (Measure.haar : Measure (AdelicGroupPoints F M))
  have hcpos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hν : dQ = c • LeftCosetSpace.discreteQuotientMeasure Δ
      (isDiscrete_rationalSubgroup F M) Measure.haar := by
    have hμ : X.μM = c • (Measure.haar : Measure (AdelicGroupPoints F M)) :=
      Measure.isMulLeftInvariant_eq_smul X.μM Measure.haar
    rw [hμ]
    unfold LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    rw [Measure.restrict_smul, Measure.map_smul _ (LeftCosetSpace.measurable_mk _).aemeasurable]
  refine ⟨(c : ℝ≥0∞) * (∫⁻ a, ‖b a‖ₑ ∂ν), mul_ne_zero (by exact_mod_cast hcpos.ne') hb0, ?_⟩
  intro k
  have hiφ : IsLeftInvariantUnder F G (parabolicLeviRationalImage F X.p X.l) φ :=
    fun g hg => hφ.2.1 g (Subgroup.mem_sup_right hg)
  have hiK : ∀ g ∈ Δ, ∀ m, ‖Kφ φ φ k.val (g * m)‖ₑ = ‖Kφ φ φ k.val m‖ₑ := by
    intro g hg m
    rw [kernel_rational_mul X.e X.β hiφ hiφ hg]
  have hcK : Continuous (fun m => Kφ φ φ k.val m) :=
    continuous_kernel X.p X.l X.e X.β continuous_const continuous_id X.hβ.1 hφ.1 hφ.1
  have hw : Measurable (fun m : M₁ => ‖X.boundaryRestriction φ (m, k)‖ₑ ^ 2) :=
    ((X.boundary_continuous hφ.1).comp (continuous_id.prodMk continuous_const)).enorm.measurable.pow_const 2
  rw [hν, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, mul_assoc]
  congr 1
  refine lintegral_rationalQuotient_haar T Ac hi I e₀ hc (fun m => ‖Kφ φ φ k.val m‖ₑ)
    (fun a => ‖b a‖ₑ) _ ?_ hiK (continuous_out Δ _ hcK.enorm hiK).measurable hb.enorm.measurable hw
  intro a m
  rw [kernel_splitComponent_mul X.e X.β hφ.2.2.1 hφ.2.2.1
    (mem_canonicalSubgroup_positivePointMap a) k.val m.property,
    InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne
      (-modulusParameter F X.P) X.l m.property, one_mul, enorm_mul, enorm_mul, sq]
  simp only [b, T, Ac, boundaryRestriction, ← ofReal_norm, Complex.norm_real, Complex.norm_conj]

/-- Finite norm with the weighted inducing measure gives a finite integral of
the absolute self-pairing kernel on the usual rational quotient. -/
private theorem boundary_finite {x : X.Space} {φ : A → ℂ} (hφ : X.IsSection x φ) :
    (∫⁻ k : D.K, ∫⁻ q : RationalQuotient F M, ‖Kφ φ φ k.val q.out‖ₑ ∂dQ ∂dk) < ∞ := by
  let f := inducedRestriction D.K X.p X.l φ
  have hf : Continuous f := by
    apply LeftCosetSpace.continuous_out_of_invariant Δ (fun (k : D.K) m => φ (j m * k.val))
    · exact hφ.1.comp (((map F X.P G X.p).continuous.comp
        ((map F M X.P X.l).continuous.comp continuous_snd)).mul continuous_fst.subtype_val)
    · intro k g hg m
      exact InducedInnerProductIntegrable.form_rational_mul hφ.2.1 hg m k.val
  let d := fun z : D.K × RationalQuotient F M => ENNReal.ofReal (inducedWeight X.l X.e X.β z.2.out)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp
    ((measurable_inducedWeight_out X.l X.e X.β X.hβ.1).comp measurable_snd)
  let μ₀ := Measure.prod dk dQ
  have hm : MemLp f 2 (μ₀.withDensity d) := (Lp.memLp (x : Lp ℂ 2 X.measure)).ae_eq hφ.2.2.2
  have hfin : (∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ₀.withDensity d) < ∞ := by
    have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hm
    simpa only [HasFiniteIntegral, enorm_pow, enorm_norm] using h.hasFiniteIntegral
  have hf2 := hf.enorm.measurable.pow_const (2 : ℕ)
  rw [lintegral_withDensity_eq_lintegral_mul μ₀ hd hf2,
    lintegral_prod _ (hd.mul hf2).aemeasurable] at hfin
  refine lt_of_eq_of_lt (lintegral_congr fun k => lintegral_congr fun q => ?_) hfin
  rw [← ofReal_norm, norm_kernel_self, abs_of_nonneg (X.hβ.2.2.1 _)]
  simp only [Pi.mul_apply, f, inducedRestriction, d, inducedWeight, normWeight]
  rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (X.hβ.2.2.1 _) (norm_nonneg _)),
    ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

/-- Continuous sections restrict to square-integrable boundary values even on
a noncompact Levi quotient. -/
theorem memLp_boundaryRestriction_of_section {x : X.Space} {φ : A → ℂ} (hφ : X.IsSection x φ) :
    MemLp (X.boundaryRestriction φ) 2 dY := by
  have hc := X.boundary_continuous hφ.1
  obtain ⟨C, hC, he⟩ := X.boundary_kernel hφ
  have hf := X.boundary_finite hφ
  have hm := hc.enorm.measurable.pow_const (2 : ℕ)
  simp_rw [he] at hf
  rw [lintegral_const_mul C hm.lintegral_prod_left', ← lintegral_prod_symm _ hm.aemeasurable] at hf
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  refine ⟨(hc.norm.pow 2).aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, enorm_pow, enorm_norm]
  apply lt_top_iff_ne_top.mpr
  intro h
  exact hf.ne (ENNReal.mul_eq_top.mpr (.inl ⟨hC, h⟩))

private theorem boundary_dense : Dense {x : X.Space | ∃ φ, X.IsSection x φ} := by
  obtain ⟨ρ, hr⟩ := (inducedRealization F G X).2.1
  obtain ⟨R, hR⟩ := ((inducedRealization F G X).2.2 hr 1 continuous_const
    _ rfl (fun _ _ => rfl)).1
  refine R.dense.mono ?_
  intro x hx
  let v : R.forms := ⟨x, hx⟩
  refine ⟨(R.eval v).val, (hR.graph _ _).mp ⟨v, rfl, ?_⟩⟩
  simp

private theorem boundary_extension :
    ∃ T : X.Space →L[ℂ] B, X.IsBoundaryRestriction T := by
  obtain ⟨C, hC, hpair⟩ := X.exists_boundaryPairing
  let a := Real.sqrt C
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  let S : Set (X.Space × B) := {p | ∃ φ, X.IsSection p.1 φ ∧
    ∃ b : B, ⇑b =ᵐ[dY] X.boundaryRestriction φ ∧ p.2 = (a : ℂ) • b}
  have hS : ∀ p ∈ S, ∀ q ∈ S, ⟪p.2, q.2⟫_ℂ = ⟪p.1, q.1⟫_ℂ := by
    rintro p ⟨φ, hφ, b, hb, hp⟩ q ⟨ψ, hψ, c, hc, hq⟩
    rw [hp, hq, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, hpair hφ hψ hb hc, show a * a = C from Real.mul_self_sqrt hC.le]
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_of_inner_eq S hS
  refine ⟨(a : ℂ)⁻¹ • T, ?_⟩
  intro x φ hφ
  have hm := X.memLp_boundaryRestriction_of_section hφ
  let b := hm.toLp _
  have hb : ⇑b =ᵐ[dY] X.boundaryRestriction φ := hm.coeFn_toLp
  have he : T x = (a : ℂ) • b := hT (x, (a : ℂ) • b) ⟨φ, hφ, b, hb, rfl⟩
  rw [smul_apply, he, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha)]
  exact hb

/-- The boundary map is determined by its values on the dense section model. -/
theorem existsUnique_boundaryRestriction :
    ∃! T : X.Space →L[ℂ] B, X.IsBoundaryRestriction T := by
  obtain ⟨T, hT⟩ := X.boundary_extension
  refine ⟨T, hT, fun U hU => ?_⟩
  have he : Set.EqOn U T {x : X.Space | ∃ φ, X.IsSection x φ} := by
    rintro x ⟨φ, hφ⟩
    exact Lp.ext ((hU hφ).trans (hT hφ).symm)
  exact ContinuousLinearMap.ext (fun x => he.closure U.continuous T.continuous (X.boundary_dense x))

/-- The pairing on continuous sections determines the comparison for all
vectors by separate continuity. -/
theorem exists_boundaryPairing_all :
    ∃ C : ℝ, 0 < C ∧ ∀ T : X.Space →L[ℂ] B, X.IsBoundaryRestriction T →
      ∀ x y : X.Space, ⟪x, y⟫_ℂ = (C : ℂ) * ⟪T x, T y⟫_ℂ := by
  obtain ⟨C, hC, hpair⟩ := X.exists_boundaryPairing
  refine ⟨C, hC, ?_⟩
  intro T hT x y
  let S := {x : X.Space | ∃ φ, X.IsSection x φ}
  have hid : Continuous (fun u : X.Space => u) := continuous_id'
  have h : Set.EqOn (fun u => ⟪u, y⟫_ℂ) (fun u => (C : ℂ) * ⟪T u, T y⟫_ℂ) S := by
    rintro u ⟨φ, hφ⟩
    have h' : Set.EqOn (fun v => ⟪u, v⟫_ℂ) (fun v => (C : ℂ) * ⟪T u, T v⟫_ℂ) S := by
      rintro v ⟨ψ, hψ⟩
      exact hpair hφ hψ (hT hφ) (hT hψ)
    exact h'.closure (continuous_const.inner hid) (by fun_prop) (X.boundary_dense y)
  exact h.closure (hid.inner continuous_const) (by fun_prop) (X.boundary_dense x)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

namespace Langlands.Stabilization.Spectral

/-- Norm-one boundary model of the full discrete induced space. -/
theorem boundaryRestriction : BoundaryRestrictionStatement := by
  intro F _ _ G M _ _ _ _ _ D X
  exact ⟨X.existsUnique_boundaryRestriction, X.exists_boundaryPairing_all⟩

end Langlands.Stabilization.Spectral

import Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact
import Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace

/-! # Harris trace isolation from relative trace realization and disjointness

The reduction uses the trace formulation of invariant Paley–Wiener in Clozel–Delorme
(1990, §5.1, Theorem 1′) and the proper-induction disjointness used in the corollary
of §5.2. The relative spectral inputs are stated on one family system at the given
central character. Covariant extension transfers realization on the full norm-one
section to the Harris test functions. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.FiniteVectors
open scoped Classical TensorProduct InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K₀" => harrisCompactFactor D C
local notation "K∞" => D.archimedeanCentralizer C

private theorem compactFactor_le_normOne : K₀ ≤ normOne σ := by
  intro k hk
  have hν : multiplier σ k = 1 := hk.2
  change (multiplier σ k) ^ 2 = 1
  rw [hν, one_pow]

/-- Left translation on functions on the norm-one section by the Harris compact factor. -/
def normOneLeftTranslation : Representation ℂ K₀ (G₁ → ℂ) :=
  (Langlands.FunctionAction.functionRepresentation G₁ G₁).comp
    (Subgroup.inclusion (compactFactor_le_normOne D C))

private theorem isLeftCompactFinite_extendFromNormOne
    {χ : Subgroup.center G →* ℂˣ} {f : G₁ → ℂ}
    (hf : IsFiniteVector (normOneLeftTranslation D C) f) :
    IsLeftCompactFinite D C (extendFromNormOne σ χ f) := by
  let extend : (G₁ → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := extendFromNormOne σ χ
      map_add' := by
        intro v w
        funext g
        exact mul_add _ _ _
      map_smul' := by
        intro a v
        funext g
        change _ * (a * _) = a * (_ * _)
        rw [mul_left_comm] }
  let sectionSpan := orbitSpan (normOneLeftTranslation D C) f
  have : FiniteDimensional ℂ sectionSpan := hf
  let translation := Langlands.FunctionAction.functionRepresentation K∞ G
  change FiniteDimensional ℂ (orbitSpan translation (extend f))
  apply Submodule.finiteDimensional_of_le (S₂ := sectionSpan.map extend)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let k₀ : K₀ := ⟨(normalized σ k.val).val, normalized_mem_harrisCompactFactor D C k⟩
  let a : ℂ := χ (scalarCentral σ (scale σ k.val⁻¹))
  refine ⟨a • normOneLeftTranslation D C k₀ f,
    sectionSpan.smul_mem a (action_mem_orbitSpan _ k₀ f), ?_⟩
  funext g
  change extendFromNormOne σ χ (a • normOneLeftTranslation D C k₀ f) g =
    extendFromNormOne σ χ f (k.val⁻¹ * g)
  let sectionProjection : G →* G₁ :=
    (MonoidHom.snd _ _).comp (splitCentreEquiv σ).symm.toMonoidHom
  have hnorm : normalized σ (k.val⁻¹ * g) =
      (normalized σ k.val)⁻¹ * normalized σ g := by
    change sectionProjection (k.val⁻¹ * g) = (sectionProjection k.val)⁻¹ * sectionProjection g
    simp only [map_mul, map_inv]
  have hscalar : scalarCentral σ (scale σ (k.val⁻¹ * g)) =
      scalarCentral σ (scale σ k.val⁻¹) * scalarCentral σ (scale σ g) := by
    rw [scale_mul]
    exact Subtype.ext (map_mul (scalarPoint σ) _ _)
  unfold extendFromNormOne
  rw [hnorm, hscalar, map_mul, Units.val_mul]
  change _ * (a * f ((normalized σ k.val)⁻¹ * normalized σ g)) =
    (a * _) * f ((normalized σ k.val)⁻¹ * normalized σ g)
  rw [mul_left_comm, mul_assoc]

private theorem continuous_testCharacter {χ : Subgroup.center G →* ℂˣ}
    (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹) :
    Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Nontrivial P.Space := P.irreducible.1
  obtain ⟨v, hv⟩ := exists_ne (0 : P.Space)
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := fun hvv => hv (inner_self_eq_zero.mp hvv)
  have hcont : Continuous fun r : ℝˣ => P.action (scalarPoint σ r⁻¹) v :=
    P.continuous_action.comp (((continuous_scalarPoint σ).comp continuous_inv).prodMk
      continuous_const)
  refine (((continuous_const (y := v)).inner hcont).div_const ⟪v, v⟫_ℂ).congr fun r => ?_
  have hcentral : scalarCentral σ r⁻¹ = (scalarCentral σ r)⁻¹ :=
    Subtype.ext (map_inv (scalarPoint σ) r)
  have hact : P.action (scalarPoint σ r⁻¹) v = (χ (scalarCentral σ r) : ℂ) • v := by
    have h : P.action (scalarPoint σ r⁻¹) v = (χ⁻¹ (scalarCentral σ r⁻¹) : ℂ) • v :=
      hP (scalarCentral σ r⁻¹) v
    simpa only [hcentral, MonoidHom.inv_apply, map_inv, inv_inv] using h
  rw [hact, inner_smul_right, mul_div_cancel_right₀ _ hvv]

/-- A smooth, compactly supported section function with finite compact translation span
extends covariantly, with the same trace integrals on the section. -/
theorem exists_testFunction_of_normOne
    {χ : Subgroup.center G →* ℂˣ} (P₀ : RealRepresentation.{u,v,w,h} D C)
    (hχ : HasCentralCharacter σ P₀.linearAction χ⁻¹)
    {f : G₁ → ℂ} (hsmooth : IsSmoothOnNormOne σ f) (hcompact : HasCompactSupport f)
    (hfinite : IsFiniteVector (normOneLeftTranslation D C) f) :
    ∃ g : TestFunction σ χ, IsLeftCompactFinite D C g.toFun ∧
      ∀ (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁) (z : ℂ),
        P.HasTrace μ g.toFun z ↔ P.HasTrace μ (f ∘ normalized σ) z := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Nontrivial (ℝ ⊗[ℚ] A) := nontrivial_realTensor D
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ
    (one_ne_zero : (1 : ℝ ⊗[ℚ] A) ≠ 0)
  let normalizedFunctional : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ := (ℓ 1)⁻¹ • ℓ
  have hfunctional : normalizedFunctional 1 = 1 := inv_mul_cancel₀ hℓ
  let g := TestFunction.ofNormOne σ normalizedFunctional hfunctional χ
    (continuous_testCharacter D C P₀ hχ) f hsmooth hcompact
  refine ⟨g, isLeftCompactFinite_extendFromNormOne D C hfinite, fun P μ z => ?_⟩
  have hrestrict : ∀ x : G₁, g.toFun x.val = (f ∘ normalized σ) x.val := by
    intro x
    have hx : normalized σ x.val = x := by
      apply Subtype.ext
      change (scalarPoint σ (scale σ x.val))⁻¹ * x.val = x.val
      rw [scale_normOne, map_one, inv_one, one_mul]
    simp only [g, TestFunction.ofNormOne_apply, Function.comp_apply, hx]
  unfold RealRepresentation.HasTrace
  simp_rw [hrestrict]

/-- Relative trace realization for a finitely supported profile on the tempered spectrum
at a fixed central character. The sums on the proper induced families vanish at all
imaginary relative parameters. -/
def HarrisFixedCentralTraceRealizationStatement
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁}
    (families : Set (BasicTraceFamily.{u,v,w,h} D C χ μ)) : Prop :=
  ∀ profile : RealRepresentation.{u,v,w,h} D C → ℂ,
    (∀ P Q, P.IsEquivalent Q → profile P = profile Q) →
    (∃ (m : ℕ) (support : Fin m → RealRepresentation.{u,v,w,h} D C),
      ∀ P, HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        profile P ≠ 0 → ∃ j, P.IsEquivalent (support j)) →
    (∀ B ∈ families, ∀ t : Fin B.dim → ℝ, ∑ k, profile (B.constituent t k) = 0) →
    ∃ f : G₁ → ℂ,
      IsSmoothOnNormOne σ f ∧ HasCompactSupport f ∧
      IsFiniteVector (normOneLeftTranslation D C) f ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        P.HasTrace μ (f ∘ normalized σ) (profile P)

/-- The constituents at imaginary parameters in the proper induced families are
inequivalent to the essentially discrete-series representations at this character. -/
def HarrisProperInductionDisjointnessStatement
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁}
    (families : Set (BasicTraceFamily.{u,v,w,h} D C χ μ)) : Prop :=
  ∀ P₀ : RealRepresentation.{u,v,w,h} D C,
    HasCentralCharacter σ P₀.linearAction χ⁻¹ → P₀.IsDiscreteSeries μ →
    ∀ B ∈ families, ∀ (t : Fin B.dim → ℝ) (k : Fin (B.length t)),
      ¬ (B.constituent t k).IsEquivalent P₀

/-- One system of proper induced families supplies both relative trace realization
and disjointness for each fixed central character and measure. -/
def HarrisTraceIsolationSpectralInputs : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
    ∃ families : Set (BasicTraceFamily.{u,v,w,h} D C χ μ),
      HarrisFixedCentralTraceRealizationStatement D C families ∧
      HarrisProperInductionDisjointnessStatement D C families

/-- The relative spectral inputs imply trace isolation for the Harris test functions. -/
def HarrisDiscreteSeriesTraceIsolationReductionStatement : Prop :=
  HarrisTraceIsolationSpectralInputs.{u,v,w,h} D C →
    HarrisDiscreteSeriesTraceIsolationStatement.{u,v,w,h} D C

theorem harrisDiscreteSeriesTraceIsolationReduction :
    HarrisDiscreteSeriesTraceIsolationReductionStatement.{u,v,w,h} D C := by
  intro hspectral χ μ hμ P₀ hdiscrete hχ _ _ c _
  obtain ⟨families, hrealize, hdisjoint⟩ := hspectral χ μ hμ
  let profile (P : RealRepresentation.{u,v,w,h} D C) : ℂ :=
    if P.IsEquivalent P₀ then c else 0
  have hprofile (P Q : RealRepresentation.{u,v,w,h} D C) (hPQ : P.IsEquivalent Q) :
      profile P = profile Q := by
    have hequiv : P.IsEquivalent P₀ ↔ Q.IsEquivalent P₀ :=
      ⟨fun h => hPQ.symm.trans h, fun h => hPQ.trans h⟩
    simp only [profile, hequiv]
  have hsupport :
      ∃ (m : ℕ) (support : Fin m → RealRepresentation.{u,v,w,h} D C),
        ∀ P, HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
          profile P ≠ 0 → ∃ j, P.IsEquivalent (support j) := by
    refine ⟨1, fun _ => P₀, fun P _ _ hP => ⟨0, ?_⟩⟩
    by_contra h
    exact hP (ite_eq_right h)
  have hsum (B : BasicTraceFamily.{u,v,w,h} D C χ μ) (hB : B ∈ families)
      (t : Fin B.dim → ℝ) : ∑ k, profile (B.constituent t k) = 0 :=
    Finset.sum_eq_zero fun k _ => ite_eq_right (hdisjoint P₀ hχ hdiscrete B hB t k)
  obtain ⟨f, hsmooth, hcompact, hfinite, htrace⟩ := hrealize profile hprofile hsupport hsum
  obtain ⟨g, hg, htransfer⟩ :=
    exists_testFunction_of_normOne D C P₀ hχ hsmooth hcompact hfinite
  refine ⟨g, hg, ?_, fun P hχP htemp hne => ?_⟩
  · have h := (htransfer P₀ μ _).2
      (htrace P₀ hχ (RealRepresentation.isTempered_of_isDiscreteSeries D C P₀ hdiscrete))
    simpa only [profile, ite_eq_left (RealRepresentation.IsEquivalent.refl P₀)] using h
  · have h := (htransfer P μ _).2 (htrace P hχP htemp)
    simpa only [profile, ite_eq_right hne] using h

end Langlands.Shimura.KottwitzReal

import Langlands.Representation.Archimedean.HarishChandraCharacterEigendistribution
import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.PEL.HarrisLeftFiniteCentralAverage
import Langlands.Shimura.PEL.HarrisNormOneRegularCharacterReduction

/-! # The trace eigendistribution of a Harris norm-one character -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Topology
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Geometry.Manifold
open scoped Classical ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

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
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "K₁" => normOneCompactStabilizer D C
local notation "K∞" => D.archimedeanCentralizer C

private local instance : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ

private local instance : SecondCountableTopology G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact secondCountableTopology_normOne σ

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C

private theorem mem_finitePart_of_restrict
    (P : RealRepresentation.{u,v,w,h} D C)
    {ξ : Subgroup.center G →* ℂˣ} (hξ : HasCentralCharacter σ P.linearAction ξ)
    {K : Subgroup G₁} (hle : K₁ ≤ K) {x : P.Space}
    (hx : FiniteVectors.IsFiniteVector
      ((P.linearAction.comp (normOne σ).subtype).comp K.subtype) x) :
    x ∈ P.finitePart.toSubmodule := by
  let ρ := (P.linearAction.comp (normOne σ).subtype).comp K.subtype
  let S := FiniteVectors.orbitSpan ρ x
  let : Module.Finite ℂ S := hx
  change Module.Finite ℂ (FiniteVectors.orbitSpan (P.linearAction.comp (K∞).subtype) x)
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  change P.action k.val x ∈ S
  let k₁ := normOneCompactProjection D C k
  let k' : K := ⟨k₁.val, hle k₁.property⟩
  let z := scalarCentral σ (scale σ k.val)
  rw [← scalarPoint_mul_normalized σ k.val, map_mul]
  change P.linearAction z (P.action (normalized σ k.val).val x) ∈ S
  rw [hξ]
  exact S.smul_mem _ (FiniteVectors.action_mem_orbitSpan ρ k' x)

/-- The given Harris regular character represents the trace eigendistribution of the
tempered Hilbert restriction on all compactly supported smooth norm-one tests. -/
def HarrisNormOneCharacterEigendistributionStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure (normOne D.rationalInvolution))
    (hμ : μ.IsHaarMeasure) (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    letI : μ.IsHaarMeasure := hμ
    ∃ (K : Subgroup G₁), IsCompact (K : Set G₁) ∧
      (∀ L : Subgroup G₁, IsCompact (L : Set G₁) → K ≤ L → L = K) ∧
      ∃ (π : IrreducibleUnitaryHilbertRepresentation.{w,h} G₁ K)
        (T : ManifoldTestFunction I₁ G₁ →ₗ[ℂ] ℂ),
        π.IsTempered μ ∧ IsHarishChandraInvariantEigendistribution I₁ T ∧
        ∀ f : ManifoldTestFunction I₁ G₁,
          IsTraceClass (π.integratedAction I₁ μ f) ∧
          Integrable (fun g : G₁ => (f : G₁ → ℂ) g * Θ g.val) μ ∧
          T f = operatorTrace (π.integratedAction I₁ μ f) ∧
          T f = ∫ g : G₁, (f : G₁ → ℂ) g * Θ g.val ∂μ

theorem harrisNormOneCharacterEigendistribution :
    HarrisNormOneCharacterEigendistributionStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hPχ hΘ
  let : μ.IsHaarMeasure := hμ
  let : Module.Finite ℚ A := D.finite_rat
  let : Nontrivial (ℝ ⊗[ℚ] A) := nontrivial_realTensor D
  obtain ⟨K, hK, hle⟩ := exists_normOneMaximalCompact D C
  let π : IrreducibleUnitaryHilbertRepresentation.{w,h} G₁ K :=
    { Space := P.Space
      action := P.action.comp (normOne σ).subtype
      continuous_action := P.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)
      unitary := hP.1
      irreducible := P.isTopologicallyIrreducible_normOne hPχ
      admissible := (isAdmissible_iff_of_normOneCompactStabilizer_le D C _ K hK.1 hle).mpr
        (P.isAdmissible_normOneCompactStabilizer hPχ) }
  have htemper : π.IsTempered μ := by
    intro p hp x y
    have hx := mem_finitePart_of_restrict D C P hPχ hle x.property
    have hy := mem_finitePart_of_restrict D C P hPχ hle y.property
    exact hP.2 p hp ⟨x, hx⟩ ⟨y, hy⟩
  have hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) :=
    Units.continuous_val.comp ((P.continuous_centralCharacter D C hPχ).comp
      ((continuous_scalarPoint σ).subtype_mk _))
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ
    (one_ne_zero : (1 : ℝ ⊗[ℚ] A) ≠ 0)
  let L : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ := (ℓ 1)⁻¹ • ℓ
  have hL : L 1 = 1 := inv_mul_cancel₀ hℓ
  have htrace (f : ManifoldTestFunction I₁ G₁) :
      IsTraceClass (π.integratedAction I₁ μ f) ∧
      Integrable (fun g : G₁ => (f : G₁ → ℂ) g * Θ g.val) μ ∧
      operatorTrace (π.integratedAction I₁ μ f) =
        ∫ g : G₁, (f : G₁ → ℂ) g * Θ g.val ∂μ := by
    let f₀ := TestFunction.ofNormOne σ L hL χ hχ (f : G₁ → ℂ)
      ((isSmoothOnNormOne_iff_contMDiff D C _).mpr f.contMDiff) f.hasCompactSupport
    obtain ⟨hint, B, hB, htr, hact⟩ := hΘ.2.2 f₀
    have hB' : B = π.integratedAction I₁ μ f := by
      ext x
      rw [(hact x).2, π.integratedAction_apply I₁ μ f]
      simp only [f₀, TestFunction.ofNormOne_apply, π, MonoidHom.comp_apply,
        Subgroup.subtype_apply]
    rw [hB'] at hB htr
    exact ⟨hB, by simpa only [f₀, TestFunction.ofNormOne_apply] using hint,
      by simpa only [f₀, TestFunction.ofNormOne_apply] using htr⟩
  let htc := fun f => (htrace f).1
  let T := π.characterTraceLinear I₁ μ htc
  refine ⟨K, hK.1, hK.2, π, T, htemper, ?_, ?_⟩
  · exact π.isHarishChandraInvariantEigendistribution_characterTraceLinear I₁ μ
      (isHarishChandraClass_normOne D C) htc
  · intro f
    exact ⟨(htrace f).1, (htrace f).2.1, rfl, (htrace f).2.2⟩

end Langlands.Shimura.KottwitzReal

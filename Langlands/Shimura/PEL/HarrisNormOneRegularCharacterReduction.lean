import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraClass
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraRegular
import Langlands.Shimura.PEL.HarrisNormOneTemperedCompact
import Langlands.Shimura.PEL.HarrisNormOneTemperedManifold
import Langlands.Shimura.PEL.HarrisNormOneTemperedPullback
import Langlands.Shimura.PEL.HarrisKottwitzNormOneAction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling

/-! # Harish-Chandra's regularity theorem gives regular Harris discrete-series characters -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Topology
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped Classical ContDiff Manifold Matrix Matrix.Norms.Operator InnerProductSpace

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
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "K₁" => normOneCompactStabilizer D C
local notation "K∞" => D.archimedeanCentralizer C

/-- Harish-Chandra's regularity theorem for irreducible unitary characters, applied to the
norm-one Harris group, gives a regular character function for every Harris discrete series
with a central character. -/
def HarrisNormOneRegularCharacterReductionStatement : Prop :=
  HarishChandraRegularCharacterStatement.{u, u, w, h} →
    HarrisNormOneDiscreteSeriesRegularCharacterStatement.{u, v, w, h} D C

variable {D C}

/-- A central character of a Harris real representation is continuous: on a nonzero vector
`v` it is read off as `⟪v, P(z) v⟫ / ⟪v, v⟫`. -/
theorem RealRepresentation.continuous_of_hasCentralCharacter
    (P : RealRepresentation.{u,v,w,h} D C) {ξ : Subgroup.center G →* ℂˣ}
    (hP : HasCentralCharacter σ P.linearAction ξ) : Continuous ξ := by
  have : Nontrivial P.Space := P.irreducible.1
  obtain ⟨x, hx⟩ := exists_ne (0 : P.Space)
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have hval : Continuous fun z : Subgroup.center G => (ξ z : ℂ) := by
    have hc : Continuous fun z : Subgroup.center G => ⟪x, P.action z.val x⟫_ℂ / ⟪x, x⟫_ℂ :=
      (continuous_const.inner (P.continuous_action.comp
        (continuous_subtype_val.prodMk continuous_const))).div_const _
    refine hc.congr fun z => ?_
    change ⟪x, P.linearAction z x⟫_ℂ / ⟪x, x⟫_ℂ = _
    rw [hP z x, inner_smul_right, mul_div_assoc, div_self hxx, mul_one]
  rw [Units.continuous_iff]
  refine ⟨hval, ?_⟩
  simp_rw [Units.val_inv_eq_inv_val]
  exact hval.inv₀ fun z => (ξ z).ne_zero

variable (D C) in
/-- The action of the full Harris stabilizer obtained from a matrix representation of its
compact factor by the scalar character `ψ` of the positive split centre. -/
private def compactTypeExtension (ψ : positiveRealScalars →* ℂˣ) {d : ℕ}
    (τ : K₁ →* Matrix (Fin d) (Fin d) ℂ) : K∞ →* Matrix (Fin d) (Fin d) ℂ where
  toFun k := (ψ (harrisCompactScalar D C k) : ℂ) • τ (normOneCompactProjection D C k)
  map_one' := by simp
  map_mul' _ _ := by simp only [_root_.map_mul, Units.val_mul, smul_mul_smul_comm]

/-- The restriction of a Harris real representation with a central character to the norm-one
group is admissible on the compact factor of the Harris stabilizer. A `K₁`-intertwiner from a
matrix representation `τ` is an intertwiner for the full stabilizer from the twist of `τ` by
the central character on the positive split centre. -/
theorem RealRepresentation.isAdmissible_normOneCompactStabilizer
    (P : RealRepresentation.{u,v,w,h} D C) {ξ : Subgroup.center G →* ℂˣ}
    (hP : HasCentralCharacter σ P.linearAction ξ) :
    Archimedean.IsAdmissible (P.action.comp (normOne σ).subtype) K₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  have hξ := P.continuous_of_hasCentralCharacter hP
  intro d τ hτ
  let ψ := positiveScalarCharacter σ ξ
  let τ' := compactTypeExtension D C ψ τ
  have hproj : Continuous (normOneCompactProjection D C) :=
    continuous_induced_rng.mpr ((continuous_normOneProjection σ).comp continuous_subtype_val)
  have hτ' : Continuous τ' :=
    (Units.continuous_val.comp ((continuous_positiveScalarCharacter σ hξ).comp
      (continuous_harrisCompactScalar D C))).smul (hτ.comp hproj)
  have hfin := P.admissible d τ' hτ'
  have hle : intertwiners (P.action.comp (normOne σ).subtype) K₁ d τ ≤
      intertwiners P.action K∞ d τ' := by
    intro T hT k x
    change T (((ψ (harrisCompactScalar D C k) : ℂ) •
      τ (normOneCompactProjection D C k)) *ᵥ x) = P.action k.val (T x)
    rw [Matrix.smul_mulVec, map_smul, hT]
    have hψ : ((ψ (harrisCompactScalar D C k) : ℂˣ) : ℂ) =
        (ξ (scalarCentral σ (scale σ k.val)) : ℂ) := by
      change ((ξ (scalarCentral σ (harrisCompactScalar D C k).val)) : ℂ) = _
      rw [harrisCompactScalar_val]
    have hc := hP (scalarCentral σ (scale σ k.val)) (P.action (normalized σ k.val).val (T x))
    change (ψ (harrisCompactScalar D C k) : ℂ) • P.action (normalized σ k.val).val (T x) =
      P.action k.val (T x)
    rw [hψ, ← hc]
    change P.action (scalarPoint σ (scale σ k.val)) (P.action (normalized σ k.val).val (T x)) =
      P.action k.val (T x)
    conv_rhs => rw [← scalarPoint_mul_normalized σ k.val, map_mul]
    rfl
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

omit [IsScalarTower E F A] in
/-- The extension from the norm-one group with split-centre covariance `ξ` is covariant under
the whole real centre for `ξ`, when the function on the norm-one group is covariant under the
central elements of norm one. -/
theorem extendFromNormOne_central_mul (ξ : Subgroup.center G →* ℂˣ) (f : G₁ → ℂ)
    (hf : ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : G₁),
      f (⟨z.val, hz⟩ * x) = (ξ z : ℂ) * f x)
    (z : Subgroup.center G) (g : G) :
    extendFromNormOne σ ξ f (z.val * g) = (ξ z : ℂ) * extendFromNormOne σ ξ f g := by
  let r : positiveRealScalars := ⟨scale σ z.val, scale_mem_positiveRealScalars σ z.val⟩
  let z₀ : Subgroup.center G := (scalarCentral σ r.val)⁻¹ * z
  have hz₀ : z₀.val ∈ normOne σ := (normalized σ z.val).property
  have hz : z.val = scalarPoint σ r.val * z₀.val := by
    change z.val = scalarPoint σ r.val * ((scalarPoint σ r.val)⁻¹ * z.val)
    rw [mul_inv_cancel_left]
  have hξz : (ξ z : ℂ) = (ξ (scalarCentral σ r.val) : ℂ) * (ξ z₀ : ℂ) := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have hscale : scale σ (z₀.val * g) = scale σ g := by
    rw [scale_mul, scale_normOne σ ⟨z₀.val, hz₀⟩, one_mul]
  have hnorm : normalized σ (z₀.val * g) = ⟨z₀.val, hz₀⟩ * normalized σ g := by
    apply Subtype.ext
    change (scalarPoint σ (scale σ (z₀.val * g)))⁻¹ * (z₀.val * g) =
      z₀.val * ((scalarPoint σ (scale σ g))⁻¹ * g)
    rw [hscale, ← mul_assoc, ← mul_assoc,
      (Subgroup.mem_center_iff.mp z₀.property ((scalarPoint σ (scale σ g))⁻¹))]
  have hkey : extendFromNormOne σ ξ f (z₀.val * g) = (ξ z₀ : ℂ) * extendFromNormOne σ ξ f g := by
    unfold extendFromNormOne
    rw [hscale, hnorm, hf z₀ hz₀, mul_left_comm]
  rw [hz, mul_assoc, extendFromNormOne_scalar_mul σ ξ f r, hkey, hξz, mul_assoc]

variable (D C)

local instance regularReductionT2Space : T2Space G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact t2Space_normOne σ
local instance regularReductionSecondCountable : SecondCountableTopology G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact secondCountableTopology_normOne σ
local instance regularReductionChartedSpace : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
local instance regularReductionLieGroup : LieGroup I₁ ∞ G₁ := normOneLieGroup D C

/-- Harish-Chandra's regularity theorem, applied to the restriction of a discrete series to
the norm-one group and extended by the central character, gives its regular character
function. -/
theorem harrisNormOneRegularCharacterReduction :
    HarrisNormOneRegularCharacterReductionStatement.{u,v,w,h} D C := by
  intro hS χ μ hμ P hP hχ
  let : Module.Finite ℚ A := D.finite_rat
  let : μ.IsHaarMeasure := hμ
  obtain ⟨K, hK, hle⟩ := exists_normOneMaximalCompact D C
  have hext : extendNormOneAction σ χ⁻¹ (P.action.comp (normOne σ).subtype) = P.action :=
    extendNormOneAction_eq σ P.action hχ
  let π : IrreducibleUnitaryHilbertRepresentation.{w, h} G₁ K :=
    { Space := P.Space
      action := P.action.comp (normOne σ).subtype
      continuous_action := P.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)
      unitary := hP.1
      irreducible := (isTopologicallyIrreducible_extendNormOneAction_iff σ χ⁻¹
        (P.action.comp (normOne σ).subtype)).mp (by rw [hext]; exact P.irreducible)
      admissible := (isAdmissible_iff_of_normOneCompactStabilizer_le D C _ K hK.1 hle).mpr
        (P.isAdmissible_normOneCompactStabilizer hχ) }
  obtain ⟨Θ₁, hcont, hcov, htrace⟩ :=
    hS ↥𝔧 ↥𝔧 I₁ G₁ (isHarishChandraClass_normOne D C) K hK.1 hK.2 μ π
  have hξ : Continuous (χ⁻¹) := P.continuous_of_hasCentralCharacter hχ
  refine ⟨extendFromNormOne σ χ⁻¹ Θ₁, ?_, ?_, ?_⟩
  · have hc : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
    have hscalar : Continuous fun g : G => ((χ⁻¹ (scalarCentral σ (scale σ g)) : ℂˣ) : ℂ) :=
      Units.continuous_val.comp (hξ.comp (hc.comp (continuous_scale σ)))
    have hΘ : ContinuousOn (fun g : G => Θ₁ (normalized σ g)) {γ | IsRegularSemisimple D C γ} :=
      hcont.comp (continuous_normalized σ).continuousOn
        fun γ hγ => isHarishChandraRegular_normalized D C hγ
    exact hscalar.continuousOn.mul hΘ
  · refine fun z g => extendFromNormOne_central_mul χ⁻¹ Θ₁ (fun z hz x => ?_) z g
    have hzc : (⟨z.val, hz⟩ : G₁) ∈ Subgroup.center G₁ :=
      Subgroup.mem_center_iff.mpr fun y =>
        Subtype.ext (Subgroup.mem_center_iff.mp z.property y.val)
    exact hcov ⟨⟨z.val, hz⟩, hzc⟩ _ (fun y => hχ z y) x
  · intro f
    have hsmooth : IsSmoothOnNormOne σ (fun g : G₁ => f.toFun g.val) := by
      intro d b g₀
      obtain ⟨Ω, F, hΩ, hg₀, hF, hf⟩ := f.smooth d b g₀.val
      exact ⟨Ω, F, hΩ, hg₀, hF, fun g hg => hf g.val hg⟩
    let f₁ : ManifoldTestFunction I₁ G₁ :=
      ⟨fun g => f.toFun g.val, (isSmoothOnNormOne_iff_contMDiff D C _).mp hsmooth, f.compact⟩
    have hfun : (fun g : G₁ => f.toFun g * extendFromNormOne σ χ⁻¹ Θ₁ g) =
        fun g => (f₁ : G₁ → ℂ) g * Θ₁ g := by
      funext g
      rw [extendFromNormOne_apply]
    obtain ⟨hint, htc, htr⟩ := htrace f₁
    rw [hfun]
    refine ⟨hint, π.integratedAction I₁ μ f₁, htc, htr, fun x => ⟨?_, ?_⟩⟩
    · have hc : Continuous (fun y : G₁ => π.action y x) :=
        π.continuous_action.comp (continuous_id.prodMk continuous_const)
      exact (f₁.contMDiff.continuous.smul hc).integrable_of_hasCompactSupport
        f₁.hasCompactSupport.smul_right
    · exact π.integratedAction_apply I₁ μ f₁ x

end Langlands.Shimura.KottwitzReal

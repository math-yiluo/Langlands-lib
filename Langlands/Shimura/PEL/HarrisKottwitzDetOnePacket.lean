import Langlands.Shimura.PEL.HarrisKottwitzDetOneRealRepresentation
import Langlands.Shimura.PEL.HarrisKottwitzMatrixCoefficientCharacter
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The determinant-one packet tests and restriction on classes -/

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.Kostant MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace LieAlgebra.Pi TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

section Signature

variable {n : ℕ} {I : Type u} [DecidableEq I] [Fintype I] {d : I}

local notation "S" => HarrisDetOneProduct n d
local notation "U" => ↥(HarrisUnitaryGroup n I d)

scoped instance harrisDetOneProductMeasurableSpace : MeasurableSpace S := borel S
scoped instance harrisDetOneProductBorelSpace : BorelSpace S := ⟨rfl⟩

variable {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀]

/-- In the determinant-one product the packet tests are unitarity, square-integrable
compact-finite coefficients, the scalar-root values, and the traceless infinitesimal character. -/
def IsHarrisDetOnePacketMember (μ : Measure S) (k : I → ℤ)
    (ξ : (I → LieAlgebra.SpecialLinear.sl (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V₀)
    (R : HarrisDetOneRealRepresentation.{u,h} n I d) : Prop :=
  (∀ (g : S) (x y : R.Space), ⟪R.action g x, R.action g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    (∀ x y : R.finitePart, MemLp (fun g : S => ⟪(x : R.Space), R.action g (y : R.Space)⟫_ℂ) 2 μ) ∧
    (∀ z (hz : ∀ i, z i ^ n = 1) (x : R.Space),
      R.action (harrisSignatureDetOneScalar n d z hz) x = harrisScalarPowerCharacter k z • x) ∧
    HasCommonInfinitesimalCharacter ξ R.lie

private def harrisDetOnePacketSetoid (μ : Measure S) (k : I → ℤ)
    (ξ : (I → LieAlgebra.SpecialLinear.sl (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V₀) :
    Setoid {R : HarrisDetOneRealRepresentation.{u,h} n I d // IsHarrisDetOnePacketMember μ k ξ R} :=
  Setoid.comap Subtype.val
    ⟨HarrisDetOneRealRepresentation.IsEquivalent, HarrisDetOneRealRepresentation.isEquivalent_equivalence⟩

/-- Equivalence classes of actual determinant-one representations in the specified fibre. -/
abbrev HarrisDetOnePacketClasses (μ : Measure S) (k : I → ℤ)
    (ξ : (I → LieAlgebra.SpecialLinear.sl (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V₀) :=
  Quotient (harrisDetOnePacketSetoid.{u,a,h} μ k ξ)

variable {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For Haar measures, square-integrability of a matrix coefficient of an action of
`HarrisUnitaryGroup n I d` with a unitary power character on the scalar circles is equivalent
to square-integrability of the corresponding coefficient of its restriction to the
determinant-one product. -/
theorem memLp_harrisDetOneProductRestrict_iff_haar
    (hn : 0 < n) (π : U →* (V →L[ℂ] V)) (k : I → ℤ)
    (hscalar : ∀ z x, π (harrisSignatureCircleScalar n d z) x = harrisScalarPowerCharacter k z • x)
    (hπ : IsContinuousRepresentation π)
    (μ : Measure U) [μ.IsHaarMeasure] (μS : Measure S) [μS.IsHaarMeasure] [SFinite μS] (x y : V) :
    MemLp (fun g : U => ⟪x, π g y⟫_ℂ) 2 μ ↔
      MemLp (fun s : S => ⟪x, harrisDetOneProductRestrict π s y⟫_ℂ) 2 μS := by
  let : MeasurableSpace (I → Circle) := borel _
  let : BorelSpace (I → Circle) := ⟨rfl⟩
  let ν : Measure (I → Circle) := Measure.haarMeasure ⊤
  let : ν.IsHaarMeasure := by unfold ν; infer_instance
  let : IsProbabilityMeasure ν := ⟨by simpa [ν] using
    (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (I → Circle))))⟩
  let μ' := (ν.prod μS).map (harrisSignatureCentralCover n d)
  let : μ'.IsHaarMeasure := isHaarMeasure_map_harrisSignatureCentralCover n d hn (ν.prod μS)
  let : LocallyCompactSpace U := locallyCompactSpace_harrisUnitaryGroup
  let B := I → Matrix (Fin n) (Fin n) ℂ
  let : SecondCountableTopology B :=
    inferInstanceAs (SecondCountableTopology (I → Fin n → Fin n → ℂ))
  let : SecondCountableTopology Bᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : B ≃ₜ Bᵐᵒᵖ).symm.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Bˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hscale : MemLp (fun g : U => ⟪x, π g y⟫_ℂ) 2 μ ↔
      MemLp (fun g : U => ⟪x, π g y⟫_ℂ) 2 μ' := by
    constructor
    · intro h
      rw [Measure.isMulLeftInvariant_eq_smul μ' μ]
      exact h.smul_measure_nnreal
    · intro h
      rw [Measure.isMulLeftInvariant_eq_smul μ μ']
      exact h.smul_measure_nnreal
  exact hscale.trans (harrisDetOneProductRestrict_matrixCoefficient_memLp_iff π hscalar
    (norm_harrisScalarPowerCharacter k) hπ ν μS x y)

end Signature

section NormOne

open NumberField _root_.Algebra
open scoped Classical

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "S" => HarrisDetOneProduct n d

variable {hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished} (hn : 0 < n)
  (μ : Measure ↥(normOne D.rationalInvolution)) [μ.IsHaarMeasure]
  (μS : Measure (HarrisDetOneProduct n C.distinguished)) [μS.IsHaarMeasure] [SFinite μS]
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
  (f : Module.Dual ℂ (ℂ ⊗[L] W)) (wt : (E →+* ℝ) → Fin n → ℤ)
  (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
    (fun i p => (wt i p : ℂ)) f)

local notation "chart" => harrisNormOneMatrixChart D C hr
local notation "k" => fun i => ∑ p, wt i p
local notation "ξ" => (harrisCoefficientDualMatrixLie D C ρ).comp harrisTracelessLieInclusion

omit [μ.IsHaarMeasure] in
include hn hχ hf in
private theorem normOnePacketScalarTest
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr) (hR : IsNormOnePacketMember D C ρ μ χ R) :
    ∀ (z : I → Circle) (x : R.Space),
      R.action ((chart).symm (harrisSignatureCircleScalar n d z)) x = harrisScalarPowerCharacter k z • x :=
  (harrisNormOneRestrictedCentralCharacter_iff_harrisScalarPower D C ρ hr hn χ hχ f wt hf R.action).mp
    hR.2.1

private theorem restrictDetOneProduct_isPacketMember
    (R : NormOneRealRepresentation.{u,v,w,h} D C hr) (hR : IsNormOnePacketMember D C ρ μ χ R) :
    IsHarrisDetOnePacketMember μS k ξ
      (R.restrictDetOneProduct hn k (normOnePacketScalarTest D C ρ hn μ χ hχ f wt hf R hR)) := by
  let hs := normOnePacketScalarTest D C ρ hn μ χ hχ f wt hf R hR
  let π := R.action.comp (chart).symm.toMonoidHom
  let T := R.restrictDetOneProduct hn k hs
  let e : T.finitePart ≃ₗ[ℂ] R.finitePart :=
    LinearEquiv.ofEq _ _ (R.restrictDetOneProduct_finitePart hn k hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s x y
    exact hR.1.1 ((chart).symm (harrisSignatureDetOneProductInclusion n d s)) x y
  · intro x y
    let xV : R.Space := (e x).val
    let yV : R.Space := (e y).val
    change MemLp (fun s : S => ⟪xV, harrisDetOneProductRestrict π s yV⟫_ℂ) 2 μS
    have hπ : IsContinuousRepresentation π :=
      R.continuous_action.comp (((chart).symm.continuous.comp continuous_fst).prodMk continuous_snd)
    let μU := harrisNormOneMatrixMeasure D C hr μ
    let : μU.IsHaarMeasure := harrisNormOneMatrixMeasure_isHaar D C hr μ
    apply (memLp_harrisDetOneProductRestrict_iff_haar hn π k hs hπ μU μS xV yV).mp
    apply (harrisNormOneMatrixMeasure_memLp_iff D C hr μ _).mpr
    change MemLp (fun g : G₁ => ⟪xV, R.action ((chart).symm (chart g)) yV⟫_ℂ) 2 μ
    simp only [ContinuousMulEquiv.symm_apply_apply]
    exact hR.1.2 (e x) (e y)
  · intro z hz x
    change R.action ((chart).symm (harrisSignatureDetOneProductInclusion n d
      (harrisSignatureDetOneScalar n d z hz))) x = _
    rw [harrisSignatureDetOneProductInclusion_scalar]
    exact hs z x
  · apply (R.restrictDetOneProduct_commonCharacter_iff hn k hs ξ).mpr
    have h : HasCommonInfinitesimalCharacter (harrisCoefficientDualMatrixLie D C ρ) R.lie := hR.2.2
    exact ((hasCommonInfinitesimalCharacter_iff_harrisTraceless _ _).mp h).2

/-- Restriction sends the norm-one packet classes to the determinant-one packet classes. -/
def harrisNormOnePacketToDetOne :
    HarrisNormOnePacketClasses.{u,v,w,a,h} D C ρ hr μ χ →
      HarrisDetOnePacketClasses.{u,a,h} μS k ξ :=
  Quotient.map
    (fun p => ⟨p.val.restrictDetOneProduct hn k
      (normOnePacketScalarTest D C ρ hn μ χ hχ f wt hf p.val p.property),
      restrictDetOneProduct_isPacketMember D C ρ hn μ μS χ hχ f wt hf p.val p.property⟩)
    (fun {p q} h => (p.val.restrictDetOneProduct_isEquivalent_iff hn k
      (normOnePacketScalarTest D C ρ hn μ χ hχ f wt hf p.val p.property) q.val
      (normOnePacketScalarTest D C ρ hn μ χ hχ f wt hf q.val q.property)).mpr h)

theorem harrisNormOnePacketToDetOne_injective :
    Function.Injective (harrisNormOnePacketToDetOne.{u,v,w,a,h} D C ρ (hr := hr)
      hn μ μS χ hχ f wt hf) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro P Q h
  apply Quotient.sound
  exact (P.val.restrictDetOneProduct_isEquivalent_iff hn k
    (normOnePacketScalarTest D C ρ hn μ χ hχ f wt hf P.val P.property) Q.val
    (normOnePacketScalarTest D C ρ hn μ χ hχ f wt hf Q.val Q.property)).mp (Quotient.exact h)

end NormOne

end Langlands.Shimura.KottwitzReal

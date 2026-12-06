import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicHeckeAction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelRealAction

/-! # The compact test acts by the real integral after Hecke translation -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open NumberField MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal LevelHecke

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "σ" => D.rationalInvolution
local notation "G₁" => (normOne D.rationalInvolution)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution

variable (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)

local notation "Forms" => D.automorphicCharacterForms C
  (D.positiveRealScalarStabilizer C) (D.kottwitzPositiveScalarCharacter χ)

local notation "πf" => D.automorphicCharacterFiniteAction C
  (D.positiveRealScalarStabilizer C) (D.kottwitzPositiveScalarCharacter χ)

local notation "πQ" => quotientFiniteRepresentation σ μH ν hν χ

variable (J : CompactOpenLevel (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))

/-- Realize the level-fixed automorphic forms in the fixed subspace of
the quotient Hilbert space. -/
def kottwitzAutomorphicLevelMap :
    fixedVectors (V := Forms) (πf) J.subgroup →ₗ[ℂ]
      quotientLevelFixed σ μH ν hν J.subgroup :=
  ((D.kottwitzAutomorphicL2 C χ ν).comp (fixedVectors (V := Forms) (πf) J.subgroup).subtype).codRestrict
    (quotientLevelFixed σ μH ν hν J.subgroup) (by
      intro φ
      let j : (πf).IntertwiningMap πQ := D.kottwitzAutomorphicL2Intertwiner C χ μH ν hν
      let y : fixedVectors (V := Lp ℂ 2 ν) (πQ) J.subgroup := fixedVectorsMap j J.subgroup φ
      change (y.val : Lp ℂ 2 ν) ∈ quotientLevelFixed σ μH ν hν J.subgroup
      rw [← fixedVectors_quotientFiniteRepresentation σ μH ν hν χ J.subgroup J.isCompact]
      exact y.prop)

variable [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [μH.IsHaarMeasure] [μH.IsMulRightInvariant]

/-- On a level-fixed automorphic form the compact quotient test acts
as the real integral after the actual finite Hecke operator. -/
theorem quotientIntegratedAction_apply_automorphicLevel
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (hμ : IsProductHaar σ μ₁ J.subgroup μH)
    (fInf : TestFunction σ χ) {R : Type*} [CommRing R] (emb : R →+* ℂ)
    (w : LevelHeckeAlgebra R J.subgroup) (φ : fixedVectors (V := Forms) (πf) J.subgroup) :
    let c : HeckeSpace ℂ J.subgroup J.subgroup := changeCoefficientRing J.subgroup emb w
    let ψ := heckeAct (V := Forms) (πf) J.subgroup J.subgroup c φ
    quotientIntegratedAction σ μH ν hν
        (compactQuotientTest σ χ J.subgroup emb J.openSubgroup.isOpen J.isCompact fInf w.val)
        (D.kottwitzAutomorphicL2 C χ ν φ.val) =
      ∫ a : G₁, fInf.toFun a.val •
        quotientRealAction σ μH ν hν a (D.kottwitzAutomorphicL2 C χ ν ψ.val) ∂μ₁ := by
  intro c ψ
  let j : (πf).IntertwiningMap πQ := D.kottwitzAutomorphicL2Intertwiner C χ μH ν hν
  let v : fixedVectors (V := Lp ℂ 2 ν) (πQ) J.subgroup := fixedVectorsMap j J.subgroup φ
  let π := quotientRightRegular Λ ν hν.right_invariant
  have hv : ∀ k ∈ J.subgroup, π ((1, k) : H) (D.kottwitzAutomorphicL2 C χ ν φ.val) =
      D.kottwitzAutomorphicL2 C χ ν φ.val :=
    (D.kottwitzAutomorphicLevelMap C χ μH ν hν J φ).prop
  have hact := D.quotientIntegratedAction_apply_fixed fInf emb J.subgroup
    J.openSubgroup.isOpen J.isCompact w.val μ₁ μH hμ ν hν
    (D.kottwitzAutomorphicL2 C χ ν φ.val) hv
  have hfinite := quotientFiniteRepresentation_heckeAct σ μH ν hν χ emb w v
  have hmap := D.kottwitzAutomorphicL2Intertwiner_heckeAct C χ μH ν hν emb w φ
  have hvec : finiteScaleTwistedHeckeSum σ (π.comp (MonoidHom.inr G₁ Gf)) χ emb w.val
      (D.kottwitzAutomorphicL2 C χ ν φ.val) = D.kottwitzAutomorphicL2 C χ ν ψ.val :=
    hfinite.symm.trans (congrArg (fun z : fixedVectors (V := Lp ℂ 2 ν) (πQ) J.subgroup => z.val)
      hmap.symm)
  exact hact.trans (congrArg
    (fun z : Lp ℂ 2 ν => ∫ a : G₁, fInf.toFun a.val • quotientRealAction σ μH ν hν a z ∂μ₁)
    hvec)

end Langlands.Shimura.CentralSimpleUnitaryData

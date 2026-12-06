import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTransfer
import Langlands.Shimura.Unitary.HarrisUnitaryBallOrbitMeasure
import Langlands.Shimura.PEL.HarrisNormOneGroupChart

/-! # The ball profile on the multiplier-one Harris group -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration
open scoped Classical ENNReal TensorProduct

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {n : ℕ}
  (D : CentralSimpleUnitaryData E F A n)
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Places" => E →+* ℝ
local notation "τ" => harrisArchimedeanInvolution n Places C.distinguished
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "G₊" => normOneUnitary σ
local notation "U" => HarrisUnitaryGroup n Places C.distinguished
local notation "B" => (ℝ ⊗[ℚ] A)

private local instance : Fintype Places := Fintype.ofFinite Places
private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

/-- The real matrix chart identifies the multiplier-one subgroup of the
Harris norm-one group with the product of archimedean unitary groups. -/
def harrisNormOneUnitaryEquiv : G₊ ≃ₜ* U :=
  D.harrisNormOneGroupChart C

/-- Inclusion of the unitary chart into the matrix similitudes recovers
the real similitude chart on the multiplier-one subgroup. -/
theorem unitaryInclusion_harrisNormOneUnitaryEquiv (g : G₊) :
    (τ).unitaryInclusion (harrisNormOneUnitaryEquiv D C g) = chart g.val.val := by
  have h := D.harrisNormOneGroupChart_symm_val C ((D.harrisNormOneGroupChart C) g)
  rw [ContinuousMulEquiv.symm_apply_apply] at h
  exact ((chart).apply_symm_apply _).symm.trans (congrArg (chart) h.symm)

section Moments

variable {r : ℕ}
  (D' : CentralSimpleUnitaryData E F A (r + 1))
  (C' : HarrisSignatureCharts D'.toSecondKindInvolution (r + 1) Φ)

/-- Every power greater than two of the distinguished inverse ball
profile has finite integral on the multiplier-one component of the
Harris norm-one group. -/
theorem lintegral_harrisNormOneBallSphericalProfile_lt_top
    (μ : Measure (normOne D'.rationalInvolution)) [μ.IsHaarMeasure]
    (i : Fin r) {p : ℝ} (hp : 2 < p) :
    (∫⁻ g : normOneUnitary D'.rationalInvolution,
      harrisBallSphericalProfile i
        (harrisUnitaryBallOrbit (harrisNormOneUnitaryEquiv D' C' g)⁻¹).val ^ p
        ∂(μ.comap (normOneUnitary D'.rationalInvolution).subtype)) < ⊤ := by
  let U' := ↥(HarrisUnitaryGroup (r + 1) Places C'.distinguished)
  let e := harrisNormOneUnitaryEquiv D' C'
  let H := normOneUnitary D'.rationalInvolution
  let μU := μ.comap H.subtype
  let : Module.Finite ℚ A := D'.finite_rat
  let : SecondCountableTopology (normOne D'.rationalInvolution) :=
    secondCountableTopology_normOne _
  let : SecondCountableTopology (normOneUnitary D'.rationalInvolution) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U' := e.symm.toHomeomorph.secondCountableTopology
  let : MeasurableSpace U' := borel U'
  let : BorelSpace U' := ⟨rfl⟩
  let : MeasurableMul₂ U' := ⟨continuous_mul.measurable⟩
  let : MeasurableInv U' := ⟨continuous_inv.measurable⟩
  let : LocallyCompactSpace U' := locallyCompactSpace_harrisUnitaryGroup
  let ν := μU.map e
  have hμ : μ.IsMulRightInvariant := isMulRightInvariant_normOne D' C' μ
  have hμU : μU.IsMulRightInvariant := Measure.IsMulRightInvariant.comap μ
    (f := H.subtype) (isOpen_normOneUnitary _).isOpenEmbedding_subtypeVal.measurableEmbedding
  have hμH : μU.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary _ μ
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hν : ν.IsHaarMeasure := e.isHaarMeasure_map μU
  have hνr : ν.IsMulRightInvariant := isMulRightInvariant_map e μU
  let f (g : U') := harrisBallSphericalProfile i (harrisUnitaryBallOrbit g⁻¹).val ^ p
  change (∫⁻ g, f (e g) ∂μU) < ⊤
  rw [← he.lintegral_map f]
  exact lintegral_harrisUnitaryBallSphericalProfile_lt_top ν i hp

end Moments

end Langlands.Shimura.KottwitzReal

import Langlands.Endoscopy.GenericIntertwining.BlockReflected
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphismProof
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine.Operators
open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory
open Classification _root_.Polynomial
universe u v z
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance cocycleFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance cocycleFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance cocycleGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance cocycleGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance cocycleCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w t : Equiv.Perm (Fin B.length)}
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
variable (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν t (permutedBlocks w π))
    (Z : Operators.{u,v} ν (t * w) π)

/-- Residual product at the tempered point, with ordered blocks. -/
def residual : ℂ := ∏ a ∈ permutationInversions B.length w, blockRatio F X.L X.D a

/-- The intertwiner preserving the prescribed Jacquet functionals for arbitrary block order. -/
def jacquetValue : InducedMap T₀ B π 0 π' (permutedParameter w 0) := X.residual • X.R.value 0

variable (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
    (π i).representation)
include hπ

theorem residual_ne_zero : X.residual ≠ 0 := by
  obtain ⟨P, hP⟩ := PairTable.exists_of_tempered.{u,v} ν (π := π) hπ
  rw [residual, hP.ratios X.presentation.factors X.dual]
  exact Units.ne_zero _

theorem jacquetValue_unique (W : Operators.{u,v} ν w π) : X.jacquetValue = W.jacquetValue := by
  obtain ⟨P, hP⟩ := PairTable.exists_of_tempered.{u,v} ν (π := π) hπ
  unfold jacquetValue residual
  rw [hP.ratios X.presentation.factors X.dual, hP.ratios W.presentation.factors W.dual,
    X.presentation.value.unique W.presentation.value]

theorem residual_mul : Z.residual = Y.residual * X.residual := by
  obtain ⟨P, hP⟩ := PairTable.exists_of_tempered.{u,v} ν (π := π) hπ
  let P' := fun i j => P (w⁻¹ i) (w⁻¹ j)
  have hP' : PairTable.{u,v} F ψ ν (B := A₀) π' P' :=
    ⟨fun i => hπ (w⁻¹ i), fun i j => hP.pair (w⁻¹ i) (w⁻¹ j)⟩
  have hw (i j : Fin B.length) (_ : i ≠ j) : hP'.weight (w i) (w j) = hP.weight i j := by
    apply Units.ext
    rw [PairTable.weight_eq, PairTable.weight_eq]
    simp [P']
  unfold residual
  rw [hP.ratios Z.presentation.factors Z.dual, hP'.ratios Y.presentation.factors Y.dual,
    hP.ratios X.presentation.factors X.dual, InversionProduct.ratios_mul w t _ _ hw, Units.val_mul]
  rfl

/-- No length hypothesis. A crossing undone at the second step contributes reciprocal factors. -/
theorem jacquetValue_mul : Z.jacquetValue = Y.jacquetValue.comp X.jacquetValue := by
  have hc := value_eq_comp_of_normalized.{u,v} normalizedCocycle
    (fun i => ⟨(hπ i).1, (hπ i).2.isAdmissible⟩) X.presentation.normalized
    Y.presentation.normalized Z.presentation.normalized X.presentation.regular
    Y.presentation.regular Z.presentation.regular
  unfold jacquetValue
  rw [X.residual_mul Y Z hπ, hc]
  ext f
  change (Y.residual * X.residual) • (Y.R.value 0 (X.R.value 0 f)) =
    Y.residual • (Y.R.value 0 (X.residual • X.R.value 0 f))
  exact (smul_smul Y.residual X.residual (Y.R.value 0 (X.R.value 0 f))).symm.trans
    (congrArg (Y.residual • ·) (map_smul (Y.R.value 0) X.residual (X.R.value 0 f)).symm)

theorem jacquetValue_bijective : Function.Bijective X.jacquetValue := by
  have h := (unitaryIsomorphism.{u,v} p F ψ ν N B π (fun i =>
    ⟨(hπ i).1, (hπ i).2.isAdmissible, glTemperedUnitarity.{u,max u v} p F T₀ (B.size i)
      (B.positive i) (π i) (π i).representation (hπ i).1 (hπ i).2⟩) w 0 (by simp)).2
      _ X.presentation.value
  have hn := X.residual_ne_zero hπ
  exact (LinearEquiv.smulOfNeZero ℂ _ X.residual hn).bijective.comp h

/-- Literal equality of the Whittaker evaluations in the two standard models. -/
theorem jacquetValue_preserves
    {ω : Module.Dual ℂ (BlockTensor T₀ B π)} (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    {Ω Ω'} (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F A₀ π' ψ ν.val.measure (permutedDual π w ω) Ω')
    (f : induced T₀ B π 0) :
    (Ω' 0).val (source F A₀ π' 0 (X.jacquetValue f)) = (Ω 0).val (source F B π 0 f) := by
  have he := chamberCoefficient.{u,v} F B ψ ν π w hπ ⟨ω, hω⟩ hn Ω Ω' hΩ hΩ' X
  have hv := he.scaled (ω := ω) (ω' := permutedDual π w ω) hΩ hΩ' hπ f
  change (Ω' 0).val (source F A₀ π' 0 (X.residual • X.R.value 0 f)) = _
  erw [map_smul (source F A₀ π' 0).toLinearEquiv, map_smul]
  exact hv

theorem jacquetValue_of_stable (hw : ∀ i, RankIso (π i) (π (w i))) :
    X.jacquetValue = X.R.value 0 := by
  rw [jacquetValue, residual, PairTable.stable hπ hw X.presentation.factors X.dual, one_smul]

theorem jacquetValue_of_twisted {K : Type z} [Field K] [Algebra K F.Carrier]
    (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1) (hcont : Continuous c)
    (hw : ∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev))) :
    X.jacquetValue = X.R.value 0 := by
  rw [jacquetValue, residual, PairTable.twisted pinnedPairTransport c hc hcont hπ hw
    X.presentation.factors X.dual, one_smul]

end Langlands.Endoscopy.GenericIntertwining.BlockLine.Operators

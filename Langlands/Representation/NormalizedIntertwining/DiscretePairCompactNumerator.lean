import Langlands.Representation.NormalizedIntertwining.DiscretePairUniversalJacquetSupport
import Langlands.Representation.NormalizedIntertwining.UnnormalizedRationality
import Langlands.Representation.Plancherel.OpenCellStandardNumerator

/-! # The cut polynomial clears the standard compact operator for two blocks -/

noncomputable section

set_option autoImplicit false

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Unnormalized

open Aubert.General Classification GeneralLinear Geometric Induction
open PadicField.TopologicalData Plancherel Plancherel.StandardIntertwining
open Plancherel.UnramifiedNormalized Plancherel.UnramifiedOperatorFamily
open MeasureTheory MeasureTheory.Measure
open _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance : TopologicalSpace F.Carrier := (T).topology
local instance : ValuativeRel F.Carrier := (T).valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance : IsTopologicalRing F.Carrier := isTopologicalRing (T)
local instance : T2Space F.Carrier := (T).fieldT2
local instance : SecondCountableTopology F.Carrier := LocalFieldTopology.secondCountableTopology _
local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

private theorem twistedSegment_scalar_uniformizer (Δ : Segment.{max uF uV, uF} T)
    {r : ℕ} (hΔ : Δ.degree = r)
    (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier))
    (hπ : IsSegmentQuotient.{max uF uV, uF} T Δ (hΔ.symm ▸ π)) (s : ℂ) (v : π) :
    Langlands.twist ((T).determinantComplexPower r s) π.representation
      (GeneralLinear.scalar (T).uniformizerUnit) v = segmentOpenUniformizerScalar Δ s • v := by
  subst r
  change ((T).determinantComplexPower Δ.degree s (GeneralLinear.scalar (T).uniformizerUnit) : ℂ) •
    π.representation (GeneralLinear.scalar (T).uniformizerUnit) v = _
  rw [segmentQuotient_scalar_apply Δ π hπ, smul_smul, ← segmentCutTwistedScalar_uniformizer_full,
    segmentCutTwistedScalar, (T).determinantComplexPower_apply, (T).determinantNorm_scalar]
  simp only [Units.val_pow_eq_pow_val, NNReal.coe_pow, Segment.degree, mul_comm]

variable {m : ℕ} (B : BlockShape (m + 1))

local notation "z" => reverseFirstBlockScalar F B (PadicField.TopologicalData.uniformizerUnit T)
local notation "Xχ" => unramifiedCharacters (leviNorms F B)

set_option Elab.async false in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem inducingAction_reverseFirstBlockScalar
    (π : Blocks.{uF, max uF uV} T B) (hB : B.length = 2)
    (Δ : Segment.{max uF uV, uF} T)
    (hΔ : Δ.degree = B.size (Fin.cast hB.symm (1 : Fin 2)))
    (hπ : IsSegmentQuotient.{max uF uV, uF} T Δ (hΔ.symm ▸ π (Fin.cast hB.symm (1 : Fin 2))))
    (s : Fin B.length → ℂ) :
    let Aₛ := embeddedInducing.{uF, max uF uV} T B π s
    ∀ v : Aₛ,
      Aₛ.representation z v =
        segmentOpenUniformizerScalar Δ (s (Fin.cast hB.symm (1 : Fin 2))) • v := by
  intro Aₛ v
  let i₁ := Fin.cast hB.symm (1 : Fin 2)
  let c (i : Fin B.length) := if i = i₁ then segmentOpenUniformizerScalar Δ (s i₁) else 1
  let g := (B.leviEquiv F.Carrier).symm z
  have hlast (i : Fin B.length) : i.rev.val = 0 ↔ i = i₁ := by
    change B.length - (i.val + 1) = 0 ↔ i = i₁
    have hi := i.isLt
    have hi₁ : i₁.val = 1 := rfl
    constructor
    · intro he
      exact Fin.ext (by omega)
    · rintro rfl
      omega
  have hg (i : Fin B.length) : g i =
      if i = i₁ then GeneralLinear.scalar (T).uniformizerUnit else 1 := by
    change (B.leviEquiv F.Carrier).symm ((B.leviEquiv F.Carrier)
      (B.blockScalarLevi F.Carrier (fun j => if j.rev.val = 0 then (T).uniformizerUnit else 1))) i = _
    rw [MulEquiv.symm_apply_apply, BlockShape.blockScalarLevi_apply]
    by_cases hz : i.rev.val = 0
    · rw [ite_eq_left hz, ite_eq_left ((hlast i).mp hz)]
    · rw [ite_eq_right hz, ite_eq_right (mt (hlast i).mpr hz)]
      simp
  let ρ := fun i => (twistedBlocks T B π s i).representation
  have hc (i : Fin B.length) (w : π i) : ρ i (g i) w = c i • w := by
    rw [hg]
    by_cases hi : i = i₁
    · subst i
      simp only [c, eq_self, ite_true]
      exact twistedSegment_scalar_uniformizer F Δ hΔ (π i₁) hπ (s i₁) w
    · simp [c, hi]
  change FiniteTensor.external ρ g v = _
  rw [FiniteTensor.external_eq_scalar_apply ρ g c hc]
  rw [show (∏ i, c i) = segmentOpenUniformizerScalar Δ (s i₁) from Fintype.prod_ite_eq' i₁ _]

set_option Elab.async false in
set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem reverseFirstBlockScalar_twist
    (π : Blocks.{uF, max uF uV} T B) (hB : B.length = 2)
    (Δ : Segment.{max uF uV, uF} T)
    (hΔ : Δ.degree = B.size (Fin.cast hB.symm (1 : Fin 2)))
    (hπ : IsSegmentQuotient.{max uF uV, uF} T Δ (hΔ.symm ▸ π (Fin.cast hB.symm (1 : Fin 2))))
    (χ : Xχ) :
    let Aχ := (embeddedInducing.{uF, max uF uV} T B π 0).twist χ.val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNorms F B) χ)
    ∀ v : Aχ, Aχ.representation z v = UnramifiedOperatorFamily.regularEval χ
      (segmentOpenUniformizerRegular F B (Fin.cast hB.symm (1 : Fin 2)) Δ) • v := by
  obtain ⟨s, rfl⟩ := parameterMap_surjective F B χ
  intro Aχ v
  rw [regularEval_segmentOpenUniformizerRegular]
  exact (congrArg (fun ρ : Representation ℂ (B.leviSubgroup F.Carrier)
    (BlockTensor.{uF, max uF uV} T B π) => ρ z v)
      (inducingAction_eq_twist.{uF, max uF uV} F B π s)).symm.trans
      (inducingAction_reverseFirstBlockScalar.{uF, uV} F B π hB Δ hΔ hπ s v)

local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin B.length))
local notation "P" => B.parabolic F.Carrier
local notation "U₀" => B.unipotentSubgroup F.Carrier
local notation "V" => targetRadical F B σ
set_option quotPrecheck false in
local notation "Q" => QuotientSpace (U := U₀) V
local notation "R" => unramifiedRegularFunctions (leviNorms F B)

/-- The clearing scalar for the two-block compact operator, obtained by evaluating
the cut polynomial at the scalar on the open cell. -/
def discretePairCompactDenominator (hB : B.length = 2)
    (Δ : Fin B.length → Segment.{uV, uF} T) : R :=
  let i₀ := Fin.cast hB.symm (0 : Fin 2)
  let i₁ := Fin.cast hB.symm (1 : Fin 2)
  (segmentPairUniversalSupportPolynomial F B i₀ i₁ (Δ i₀) (Δ i₁)).eval
    (segmentOpenUniformizerRegular F B i₁ (Δ i₁))

local instance : MeasurableSpace V := borel _
local instance : BorelSpace V := ⟨rfl⟩
local instance : MeasurableSpace ((U₀).subgroupOf V) := borel _
local instance : BorelSpace ((U₀).subgroupOf V) := ⟨rfl⟩
local instance : MeasurableSpace Q := borel _
local instance : BorelSpace Q := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]

private theorem inversionMeasure_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts (inversionMeasure T B μF σ) := by
  let N := inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)
  let _ : MeasurableSpace N := borel _
  let _ : BorelSpace N := ⟨rfl⟩
  let e := (inversionCoordinates (F := F.Carrier) (B.blockPermutation σ⁻¹)).symm
  let μN : Measure N := Measure.map e (Measure.pi fun _ => μF)
  let _ : IsFiniteMeasureOnCompacts μN := IsFiniteMeasureOnCompacts.map _ e
  rw [inversionMeasure_eq_map F B σ μF]
  exact IsFiniteMeasureOnCompacts.map μN (inversionQuotientChart F B σ)

variable (μV : Measure (targetRadical F B (Fin.revPerm : Equiv.Perm (Fin B.length))))
  (μI : Measure ((B.unipotentSubgroup F.Carrier).subgroupOf
    (targetRadical F B (Fin.revPerm : Equiv.Perm (Fin B.length)))))
  [IsHaarMeasure μV] [μV.Regular] [IsMulRightInvariant μV]
  [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
  (hqν : QuotientIntegration.IsCompatible
    ((B.unipotentSubgroup F.Carrier).subgroupOf
      (targetRadical F B (Fin.revPerm : Equiv.Perm (Fin B.length)))) μV μI
    (inversionMeasure F.canonicalTopologicalData B μF (Fin.revPerm : Equiv.Perm (Fin B.length))))

set_option Elab.async false in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Multiplication by the evaluated cut polynomial makes the standard compact
operator polynomial on every region where the integral has full domain. -/
def DiscretePairCompactNumeratorStatement : Prop :=
  have := ‹μF.IsAddHaarMeasure›;
  have := ‹BorelSpace F.Carrier›;
  ∀ (π : Blocks.{uF, max uF uV} T B) (hB : B.length = 2)
    (Δ : Fin B.length → Segment.{max uF uV, uF} T)
    (hΔ : ∀ i, (Δ i).degree = B.size i),
    (∀ i, (T).IsSegmentQuotient (Δ i) ((hΔ i).symm ▸ π i)) →
    (Δ (Fin.cast hB.symm (1 : Fin 2))).rank = (Δ (Fin.cast hB.symm (0 : Fin 2))).rank →
    ∀ (Ω : Set Xχ),
      let A := embeddedInducing T B π 0
      ∀ (hfull : ∀ χ : Ω, domain B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) V
        (A.twist χ.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNorms F B) χ.val))
        (inversionMeasure T B μF σ) = ⊤),
      IsPolynomialOperatorOn Ω (fun χ =>
        (discretePairCompactDenominator F B hB Δ).val χ.val •
          unnormalizedCompactOperator F B σ μF μV μI hqν A χ.val (hfull χ))

set_option Elab.async false in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem discretePairCompactNumerator :
    DiscretePairCompactNumeratorStatement.{uF, uV} F B μF μV μI hqν := by
  intro π hB Δ hΔ hπ hrank Ω A hfull
  let i₀ := Fin.cast hB.symm (0 : Fin 2)
  let i₁ := Fin.cast hB.symm (1 : Fin 2)
  let poly := segmentPairUniversalSupportPolynomial F B i₀ i₁ (Δ i₀) (Δ i₁)
  let a₀ := segmentOpenUniformizerRegular F B i₁ (Δ i₁)
  obtain ⟨j, e, hj, he⟩ := discretePairOpenCellChart F B T
  have hQ : T2Space Q :=
    QuotientIntegration.leftQuotient_t2Space _
      ((B.isClosed_unipotentSubgroup F.Carrier).preimage continuous_subtype_val)
  have hP : CompactSpace (LeftQuotient P) :=
    compactSpace_leftQuotient_of_compact_representatives P (isCompact_compactOpen F (m + 1))
      (fun g => by
        obtain ⟨p, k, hg⟩ := exists_parabolic_mul_compactOpen F B g
        exact ⟨p, p.property, k, k.property, hg⟩)
  exact openCellStandardNumerator B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
    (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
    (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
    (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B) A
    (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
    (targetRadical_isUnimodular F B σ) (isClosed_targetParabolic F B σ)
    (exists_targetParabolic_mul_compactOpen F B σ) (continuous_targetProjection F B σ)
    (inversionMeasure T B μF σ) μV μI hqν (B.isClosed_leviSubgroup F.Carrier)
    (squaredModulusCompatibility F B σ) Ω hfull j z poly a₀ hQ
    (inversionMeasure_isFiniteMeasureOnCompacts F B μF) hP hj ⟨e, he⟩
    (fun χ => reverseFirstBlockScalar_twist.{uF, uV} F B π hB (Δ i₁) (hΔ i₁) (hπ i₁) χ.val)
    (discretePairUniversalJacquetSupport.{uF, uV} F B π hB Δ hΔ hπ hrank)

end Langlands.NormalizedIntertwining.Unnormalized

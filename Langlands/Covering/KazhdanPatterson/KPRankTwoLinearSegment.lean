import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalParameters
import Langlands.Representation.Classification.SegmentSpecialConstituentExistenceProof
import Langlands.Representation.Classification.SegmentZelevinskyConstituentExistenceProof
import Langlands.Representation.Classification.SegmentEssentialSquareIntegrableClassificationProof
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison

/-! # The two ordinary principal series as segment inductions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear PadicField.TopologicalData Classification

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] (χ : Fin 2 → Fˣ →* ℂˣ) (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
  (hχ : χ 0 = χ 1 * kpAbsoluteValueCharacter F)

local notation "T₀" => CharZeroLocalField.topologicalData F
local notation "A₁" => rankTwoLineObject χ ho 1

/-- The length-two segment beginning with the lower of the two characters. -/
def rankTwoSegment : (T₀).Segment.{0,0} := ⟨rankTwoLineDatum χ ho 1, 2, by decide⟩

private theorem factor_zero :
    letI := (T₀).topology
    ((T₀).segmentFactor (A₁).obj 0).representation = rankTwoLines χ 1 := by
  change twist ((T₀).determinantPowerCharacter 1 0) (rankTwoLines χ 1) = _
  have he : (T₀).determinantPowerCharacter 1 0 = 1 := by
    ext g
    change (realPowerCharacter ((T₀).determinantNorm 1) 0 g : ℂ) = 1
    rw [coe_realPowerCharacter, Real.rpow_zero, Complex.ofReal_one]
  rw [he, twist_one]
  rfl

include hχ

private theorem factor_one :
    letI := (T₀).topology
    ((T₀).segmentFactor (A₁).obj 1).representation = rankTwoLines χ 0 := by
  change twist ((T₀).determinantPowerCharacter 1 1) (rankTwoLines χ 1) = _
  have he : (T₀).determinantPowerCharacter 1 1 = (kpAbsoluteValueCharacter F).comp
      (determinant (n := 1)) := by
    ext g
    change (realPowerCharacter ((T₀).determinantNorm 1) 1 g : ℂ) =
      (kpAbsoluteValueCharacter F (determinant g) : ℂ)
    rw [coe_realPowerCharacter, (T₀).determinantNorm_coe, Real.rpow_one, kpAbsoluteValueCharacter_apply]
    exact congrArg Complex.ofReal ((T₀).residueNormalizedAbsoluteValue_eq_normalizedAbs _).symm
  unfold rankTwoLines characterRepresentation
  erw [he, twist_twist, hχ, mul_comm]
  rfl

omit hχ [CharZero F] in
private theorem induced_equiv {ρ τ : Fin 2 → Representation ℂ (GeneralLinear 1 F) ℂ} (h : ρ = τ) :
    let I := fun f : Fin 2 → Representation ℂ (GeneralLinear 1 F) ℂ =>
      (LocalFieldData.ofInstances F).normalizedProductInduced (BlockShape.singletons 2)
        (V := fun _ => ℂ) f
    Nonempty ((I ρ).Equiv (I τ)) := by
  subst τ
  exact ⟨Representation.Equiv.refl _⟩

/-- The decreasing normalized induction is the given principal series. -/
theorem rankTwo_segment_down :
    letI := (T₀).topology
    Nonempty (((T₀).segmentInducedDown (A₁).obj 2 Nat.one_pos).representation.Equiv
      (rankTwoLinearPrincipal χ)) := by
  let := (T₀).topology
  apply induced_equiv (F := F) (ρ := fun i : Fin 2 =>
    ((T₀).segmentFactor (A₁).obj ((2 - 1 - i.val : ℕ) : ℝ)).representation) (τ := rankTwoLines χ)
  funext i
  fin_cases i
  · change ((T₀).segmentFactor (A₁).obj ((1 : ℕ) : ℝ)).representation = rankTwoLines χ 0
    rw [Nat.cast_one]
    exact factor_one χ ho hχ
  · change ((T₀).segmentFactor (A₁).obj ((0 : ℕ) : ℝ)).representation = rankTwoLines χ 1
    rw [Nat.cast_zero]
    exact factor_zero χ ho

/-- The increasing induction reverses the order of the characters. -/
theorem rankTwo_segment_up :
    letI := (T₀).topology
    Nonempty (((T₀).segmentInduced (A₁).obj 2 Nat.one_pos).representation.Equiv
      (rankTwoLinearPrincipal (χ ∘ Fin.rev))) := by
  let := (T₀).topology
  apply induced_equiv (F := F) (ρ := fun i : Fin 2 =>
    ((T₀).segmentFactor (A₁).obj (i.val : ℝ)).representation) (τ := rankTwoLines (χ ∘ Fin.rev))
  funext i
  fin_cases i
  · change ((T₀).segmentFactor (A₁).obj ((0 : ℕ) : ℝ)).representation = rankTwoLines χ 1
    rw [Nat.cast_zero]
    exact factor_zero χ ho
  · change ((T₀).segmentFactor (A₁).obj ((1 : ℕ) : ℝ)).representation = rankTwoLines χ 0
    rw [Nat.cast_one]
    exact factor_one χ ho hχ

include ho
set_option maxHeartbeats 1800000 in
/-- The special constituent is essentially square-integrable and the two orders
exchange the irreducible heads and socles. -/
theorem rankTwo_linear_segment_factors :
    ∃ X Z : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F),
      IsIrreducibleSocle (rankTwoLinearPrincipal χ) X.representation ∧
      IsIrreducibleHead (rankTwoLinearPrincipal (χ ∘ Fin.rev)) X.representation ∧
      JacquetLanglands.IsEssentiallySquareIntegrable X.representation ∧
      IsIrreducibleHead (rankTwoLinearPrincipal χ) Z.representation ∧
      IsIrreducibleSocle (rankTwoLinearPrincipal (χ ∘ Fin.rev)) Z.representation := by
  let E := CharZeroLocalField.padicField F
  let T := CharZeroLocalField.topologicalData F
  let := T.topology
  let Δ := rankTwoSegment χ ho
  let A := rankTwoLineObject χ ho 1
  have hA : Δ.base.IsRepresentedBy A := rfl
  obtain ⟨X, hX, hXd⟩ := segmentSpecialConstituentExistence E T Δ
  obtain ⟨Z, hZ, hZd⟩ := segmentZelevinskyConstituentExistence E T Δ
  obtain ⟨ed⟩ := rankTwo_segment_down χ ho hχ
  obtain ⟨eu⟩ := rankTwo_segment_up χ ho hχ
  have hi := hXd A hA
  have hess := (segmentEssentialSquareIntegrableClassification E T 2 (by decide) X hi.1).mpr
    ⟨Δ, rfl, hX⟩
  exact ⟨X, Z, hi.of_equiv ed, ((T.isSegmentHead_iff Δ X A hA).mp hX).of_equiv eu,
    (JacquetLanglands.isEssentiallySquareIntegrable_iff_padic T X.representation).mpr hess,
    (hZd A hA).of_equiv ed, ((T.isSegmentSocle_iff Δ Z A hA).mp hZ).of_equiv eu⟩

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearSequence
import Langlands.Representation.Classification.SegmentFullJacquetProof
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.HeadTargetTransport

/-! # The Jacquet module of the ordinary rank-two special constituent -/

noncomputable section
namespace Langlands.KazhdanPatterson

open GeneralLinear PadicField.TopologicalData Classification

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] (χ : Fin 2 → Fˣ →* ℂˣ) (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
  (hχ : χ 0 = χ 1 * kpAbsoluteValueCharacter F)

local notation "T₀" => CharZeroLocalField.topologicalData F
local notation "A₁" => rankTwoLineObject χ ho 1

/-- The two ordinary inducing lines as a family on the singleton Levi. -/
def rankTwoLinearFactors (i : Fin 2) : SmoothRep.{0,0,0} ℂ (GeneralLinear 1 F) :=
  (rankTwoLineObject χ ho i).obj

private theorem line_zero :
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

private theorem line_one :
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

omit hχ [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem external_equiv {ρ τ : Fin 2 → Representation ℂ (GeneralLinear 1 F) ℂ} (h : ρ = τ) :
    let E := fun f : Fin 2 → Representation ℂ (GeneralLinear 1 F) ℂ =>
      FiniteTensor.external (V := fun _ => ℂ) f
    Nonempty ((E ρ).Equiv (E τ)) := by
  subst τ
  exact ⟨Representation.Equiv.refl _⟩

private theorem down_factors :
    letI := (T₀).topology
    Nonempty ((FiniteTensor.externalSmoothObject
      ((T₀).segmentFactorsDown (A₁).obj 2 Nat.one_pos)).representation.Equiv
      (FiniteTensor.externalSmoothObject (rankTwoLinearFactors χ ho)).representation) := by
  let := (T₀).topology
  have h : (fun i : Fin 2 => ((T₀).segmentFactor (A₁).obj ((2 - 1 - i.val : ℕ) : ℝ)).representation) =
      rankTwoLines χ := by
    funext i
    fin_cases i
    · change ((T₀).segmentFactor (A₁).obj ((1 : ℕ) : ℝ)).representation = rankTwoLines χ 0
      rw [Nat.cast_one]
      exact line_one χ ho hχ
    · change ((T₀).segmentFactor (A₁).obj ((0 : ℕ) : ℝ)).representation = rankTwoLines χ 1
      rw [Nat.cast_zero]
      exact line_zero χ ho
  exact external_equiv (F := F) h

set_option maxHeartbeats 380000 in
/-- The ordinary special subrepresentation has precisely the two inducing lines in
its normalized Jacquet module, in decreasing order. -/
theorem rankTwo_special_jacquet {X : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F)}
    (hx : IsIrreducibleSocle (rankTwoLinearPrincipal χ) X.representation) :
    let T := LocalFieldData.ofInstances F
    Nonempty (((T.normalizedJacquetFunctor (BlockShape.singletons 2)).obj X).representation.Equiv
      (FiniteTensor.externalSmoothObject (rankTwoLinearFactors χ ho)).representation) := by
  let E := CharZeroLocalField.padicField F
  let T := CharZeroLocalField.topologicalData F
  let := T.topology
  let Δ := rankTwoSegment χ ho
  let A := rankTwoLineObject χ ho 1
  have hA : Δ.base.IsRepresentedBy A := rfl
  obtain ⟨Y, hy, hyd⟩ := segmentSpecialConstituentExistence E T Δ
  obtain ⟨ed⟩ := rankTwo_segment_down χ ho hχ
  obtain ⟨hi, i, hi', _⟩ := (hyd A hA).of_equiv ed
  obtain ⟨e⟩ := hx.nonempty_equiv_of_subrepresentation hi i hi'
  have head : T.IsSegmentHead Δ X := ⟨A, hA, ((T.isSegmentHead_iff Δ Y A hA).mp hy).of_targetEquiv e⟩
  have he := (segmentFullJacquetFormula E T).2 Δ A X hA head.isSegmentQuotient
  obtain ⟨eJ⟩ := he
  obtain ⟨eT⟩ := down_factors χ ho hχ
  exact ⟨eJ.trans eT⟩

end Langlands.KazhdanPatterson

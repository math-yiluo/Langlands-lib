import Langlands.Representation.Classification.SpehPairRecurrence
import Langlands.Representation.Classification.TadicSpehHeads
import Langlands.Representation.Classification.TadicBlockCombinatorics
import Langlands.Representation.Classification.SpehUnitarizabilityProof
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.Classification.UnitaryExponentScalarNormProof
import Langlands.Representation.Classification.MultisegmentConstituentRealTwistCompatibilityProof
import Langlands.Representation.Classification.SupercuspidalSupportTwist
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! Centers of unitary-based segments, unitarity of centered Speh heads, and
irreducibility of the product of two Speh heads with the same center. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Classification.SpehPair

open _root_.CategoryTheory GeneralLinear PadicField.TopologicalData SegmentCenter

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

section Centers

/-- A unitary cuspidal class has scalar-uniformizer norm one. -/
theorem scalarUniformizerNorm_eq_one_of_isUnitary {ρ : T.CuspidalDatum.{uV, uF}}
    (hρ : ρ.IsUnitary) : ρ.scalarUniformizerNorm = 1 := by
  let := T.topology
  have hu : IsUnitarizable ρ.representative.obj.representation := by
    have h : GeneralLinear.SupercuspidalClass.IsUnitarizable ρ.cls := hρ
    rw [← Quotient.out_eq ρ.cls] at h
    exact h
  let := ρ.representative.property.1
  let : Nontrivial ρ.representative.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear ρ.rank F.Carrier)) ρ.representative.obj.representation.asModule
  let u : UnitaryExponentData (T.determinantNorm ρ.rank) ρ.representative.obj.representation :=
    ⟨0, by simpa only [neg_zero, realPowerTwist_zero] using hu.some⟩
  let z := LocalFactor.PadicAbelian.uniformizerUnit T
  have hnorm := unitaryExponentScalarNorm (GeneralLinear ρ.rank F.Carrier) ρ.representative.obj
    (T.determinantNorm ρ.rank) ρ.representative.obj.representation u (scalar z) _
    (ρ.scalarCharacter_acts z)
  change ‖(ρ.scalarCharacter z : ℂ)‖ = 1
  rw [hnorm]
  exact Real.rpow_zero _

/-- The centered segment `ν^x Δ[d]^ρ` of a unitary `ρ` has center `x`. -/
theorem hasCenter_tadicCenteredSegment {ρ : T.CuspidalDatum.{uV, uF}} (hρ : ρ.IsUnitary)
    (d : ℕ) (hd : 0 < d) (x : ℝ) : HasCenter (tadicCenteredSegment ρ d hd x) x := by
  have h0 : ∀ s : ℝ, s = 0 → (ρ.twist s).scalarUniformizerNorm = 1 := by
    rintro s rfl
    rw [CuspidalDatum.twist_zero]
    exact scalarUniformizerNorm_eq_one_of_isUnitary hρ
  unfold HasCenter
  change ((ρ.twist (x - ((d : ℝ) - 1) / 2)).twist (((d : ℝ) - 1) / 2 - x)).scalarUniformizerNorm = 1
  rw [CuspidalDatum.twist_twist]
  exact h0 _ (by ring)

/-- A segment whose base is `ν^x ρ` is the centered segment of `ρ` at `x + (m-1)/2`. -/
theorem eq_tadicCenteredSegment {Γ : T.Segment.{uV, uF}} {ρ : T.CuspidalDatum.{uV, uF}} {x : ℝ}
    (hx : Γ.base = ρ.twist x) :
    Γ = tadicCenteredSegment ρ Γ.length Γ.length_pos (x + ((Γ.length : ℝ) - 1) / 2) := by
  obtain ⟨b, ℓ, hℓ⟩ := Γ
  change b = ρ.twist x at hx
  subst hx
  change Segment.mk (ρ.twist x) ℓ hℓ =
    Segment.mk (ρ.twist (x + ((ℓ : ℝ) - 1) / 2 - ((ℓ : ℝ) - 1) / 2)) ℓ hℓ
  congr 2
  ring

/-- A segment with center `c` is the twist by `ν^c` of a centered segment of a unitary
cuspidal class. -/
theorem exists_unitary_of_hasCenter {Γ : T.Segment.{max uF uV, uF}} {c : ℝ}
    (hc : HasCenter Γ c) :
    ∃ ρ : T.CuspidalDatum.{max uF uV, uF}, ρ.IsUnitary ∧
      Γ.twist (-c) = tadicCenteredSegment ρ Γ.length Γ.length_pos 0 := by
  obtain ⟨ρ, x, hρ, hx⟩ := TadicBlockCombinatorics.exists_unitary_twist Γ.base
  have hΓ := eq_tadicCenteredSegment hx
  have hc' : HasCenter Γ (x + ((Γ.length : ℝ) - 1) / 2) := by
    rw [hΓ]
    exact hasCenter_tadicCenteredSegment hρ _ _ _
  have hcx := HasCenter.unique hc hc'
  refine ⟨ρ, hρ, ?_⟩
  rw [← hcx] at hΓ
  calc Γ.twist (-c) = (tadicCenteredSegment ρ Γ.length Γ.length_pos c).twist (-c) :=
        congrArg (Segment.twist (-c)) hΓ
    _ = tadicCenteredSegment ρ Γ.length Γ.length_pos 0 := by
        rw [tadicCenteredSegment_eq_twist ρ Γ.length Γ.length_pos c, Segment.twist_twist,
          neg_add_cancel, Segment.twist_zero]

end Centers

section Unitary

/-- After the twist by `ν^(-c)`, a Langlands head of the centered multisegment of a
segment with center `c` is irreducible and unitarizable (a Speh representation). -/
theorem segmentFactor_isUnitarizable_of_hasCenter {Γ : T.Segment.{max uF uV, uF}} {c : ℝ}
    (hc : HasCenter Γ c) {k : ℕ} (hk : 0 < k) {N : ℕ} (hN : 0 < N)
    {S : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    (hS : (spehSegmentMultisegment Γ k).IsLanglandsHead S) :
    letI := T.topology
    (T.segmentFactor S (-c)).IsIrreducible ∧
      IsUnitarizable (T.segmentFactor S (-c)).representation := by
  let := T.topology
  obtain ⟨ρ, hρ, hΓ⟩ := exists_unitary_of_hasCenter hc
  have hS0 : (tadicMultisegment ρ k Γ.length Γ.length_pos).IsLanglandsHead
      (T.segmentFactor S (-c)) := by
    have h := ((multisegmentConstituentRealTwistCompatibility.{uF, max uF uV} F T N hN
      (spehSegmentMultisegment Γ k) (-c) S).2).mp hS
    rw [spehSegmentMultisegment_twist, hΓ] at h
    rw [← spehSegments_multiset]
    exact h
  have hirr : (T.segmentFactor S (-c)).IsIrreducible := by
    obtain ⟨_, _, _, _, hhead⟩ := hS0
    exact hhead.1
  refine ⟨hirr, ?_⟩
  obtain ⟨D, SD, hD, hSpeh, ⟨e⟩⟩ := exists_isSpeh_of_isLanglandsHead hρ Γ.length_pos hk hS0
  have hu : IsUnitarizable SD.representation := spehUnitarizability.{uF, uV} F T D hSpeh.1 SD hSpeh
  subst hD
  exact (isUnitarizable_iff_of_equiv (SmoothRep.equivOfIso e)).mp hu

end Unitary

section Product

/-- A normalized product is irreducible when the product of the factors twisted by a
common determinant power is irreducible. -/
theorem normalizedProduct_isIrreducible_of_twist {n : ℕ} (Bs : BlockShape n) (s : ℝ)
    (A : letI := T.topology
      ∀ i : Fin Bs.length, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (Bs.size i) F.Carrier))
    (h : letI := T.topology
      ((T.normalizedProductInductionFunctor Bs).obj
        (fun i => (A i).twist (T.determinantPowerCharacter (Bs.size i) s)
          (T.isOpen_ker_determinantPowerCharacter (Bs.size i) s))).IsIrreducible) :
    letI := T.topology
    ((T.normalizedProductInductionFunctor Bs).obj A).IsIrreducible := by
  let := T.topology
  have h' := SmoothRep.isIrreducible_of_iso (normalizedProductDeterminantTwistIso Bs s A).symm h
  exact (SmoothRep.isIrreducible_twist_iff _ _ _).mp h'

set_option maxHeartbeats 1000000 in
/-- Two Langlands heads of centered multisegments of segments with the same center
have an irreducible product (Bernstein's irreducibility of unitary products, after
the common twist). -/
theorem prod_isIrreducible_of_hasCenter_eq {Γ Γ' : T.Segment.{max uF uV, uF}} {c : ℝ}
    (hc : HasCenter Γ c) (hc' : HasCenter Γ' c) {k k' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (hA : (spehSegmentMultisegment Γ k).IsLanglandsHead A)
    (hB : (spehSegmentMultisegment Γ' k').IsLanglandsHead B) :
    letI := T.topology
    (prod T ha hb A B).IsIrreducible := by
  let := T.topology
  obtain ⟨hA0, hA1⟩ := segmentFactor_isUnitarizable_of_hasCenter hc hk ha hA
  obtain ⟨hB0, hB1⟩ := segmentFactor_isUnitarizable_of_hasCenter hc' hk' hb hB
  refine normalizedProduct_isIrreducible_of_twist (Shahidi.twoBlocks a b ha hb) (-c)
    (Parabolic.pairSmoothFamily T A B) ?_
  refine (bernsteinUnitaryProductIrreducibility.{uF, uV} F T (a + b)
    (Shahidi.twoBlocks a b ha hb) _ ?_).1
  intro i
  match i with
  | 0 => exact ⟨hA0, hA1⟩
  | 1 => exact ⟨hB0, hB1⟩

end Product

end Langlands.Classification.SpehPair

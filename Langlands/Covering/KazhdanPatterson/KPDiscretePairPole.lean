import Langlands.Representation.RankinSelberg.SegmentHeadFactorProof
import Langlands.Representation.RankinSelberg.SegmentPairPoleOrder
import Langlands.Representation.RankinSelberg.SupercuspidalUnequalRankLFactorReduction
import Langlands.Representation.RankinSelberg.LocalFieldSupercuspidalPairPolesProof
import Langlands.Representation.RankinSelberg.SupercuspidalLFactorCharacterizationSupport
import Langlands.Representation.Classification.CenteredUnitarySegmentParametrization
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedReduction

/-! # Pole bound for a pair of discrete series -/

noncomputable section
namespace Langlands.KazhdanPatterson
open RankinSelberg MeasureTheory HarmonicAnalysis GeneralLinear Classification _root_.Polynomial

section Padic
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local notation "T" => F.canonicalTopologicalData
local instance pairTopology : TopologicalSpace F.Carrier := (T).topology
local instance pairGroupTopology (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearTopologicalGroup n

private theorem unique_measure (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν ν' : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) {n t : ℕ}
    (π : SmoothRep ℂ (GeneralLinear n F.Carrier)) (ρ : SmoothRep ℂ (GeneralLinear t F.Carrier))
    {P Q : ℂ[X]} (hP : IsPadicRankLPolynomial F ψ ν π.representation ρ.representation P)
    (hQ : IsPadicRankLPolynomial F ψ ν' π.representation ρ.representation Q) : P = Q := by
  cases n with
  | zero => exact False.elim hP
  | succ n =>
    cases t with
    | zero => exact False.elim hP
    | succ t =>
      exact (isPadicRankLPolynomial_succ.mp hP).unique_of_measure
        (isPadicRankLPolynomial_succ.mp hQ)

set_option maxHeartbeats 900000 in
private theorem segment_pair (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) {n t : ℕ}
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear n F.Carrier))
    (ρ : SmoothRep.{0,0,0} ℂ (GeneralLinear t F.Carrier))
    (Δ Δ' : (T).Segment.{0,0}) (hn : Δ.degree = n) (ht : Δ'.degree = t)
    (hπ : (T).IsSegmentHead Δ (hn.symm ▸ π)) (hρ : (T).IsSegmentHead Δ' (ht.symm ▸ ρ))
    {P : ℂ[X]} (hP : IsPadicRankLPolynomial F ψ ν π.representation ρ.representation P) :
    P.rootMultiplicity 1 ≤ 1 := by
  subst n t
  obtain ⟨ν₀⟩ := HighlyRamified.nonempty_selfDualHaar F ψ
  obtain ⟨A, hA, -⟩ := id hπ
  obtain ⟨B, hB, -⟩ := id hρ
  obtain ⟨Q, _, hQ, _⟩ := segmentHeadLFactor p F ψ ν₀ Δ Δ' π ρ A B hπ hρ hA hB
  rw [unique_measure F ψ ν ν₀.val π ρ hP hQ]
  change lPolynomialPoleOrderAtZero Q ≤ 1
  rw [lPolynomialPoleOrderAtZero_of_segmentHeads ν₀ segmentHeadLFactor
    supercuspidalEqualRankLFactor supercuspidalUnequalRankLFactor
    (fun r S => SupercuspidalLFactorCharacterization.isOfWhittakerType_of_isSupercuspidal
      F ψ r S.obj S.property.1 S.property.2) Δ Δ' π ρ hπ hρ hQ]
  split <;> simp

private theorem padic_pair {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear (r+1) F.Carrier) V)
    (τ' : Representation ℂ (GeneralLinear (r+1) F.Carrier) W)
    (hi : τ.IsIrreducible) (hq : (T).IsSquareIntegrable τ)
    (hi' : τ'.IsIrreducible) (hq' : (T).IsSquareIntegrable τ')
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (P : ℂ[X])
    (hP : IsPadicSymmetricLPolynomial F ψ ν τ (smoothContragredient τ') P) :
    P.rootMultiplicity 1 ≤ 1 := by
  have hiσ := CompactSplitting.isIrreducible_smoothContragredient
    (compactOpen_cofinal F T (r+1)) τ' hq'.isAdmissible hi'
  have hqσ := (T).isSquareIntegrable_smoothContragredient τ' hq'
  let π := SmoothRep.of τ hq.isAdmissible.1
  let ρ := SmoothRep.of (smoothContragredient τ') hqσ.isAdmissible.1
  let a := squareIntegrableSegmentParameter F T (r+1) (Nat.succ_pos _) π hi hq
  let b := squareIntegrableSegmentParameter F T (r+1) (Nat.succ_pos _) ρ hiσ hqσ
  exact segment_pair F ψ ν π ρ a.segment b.segment a.degree_eq b.degree_eq a.head b.head
    (isPadicRankLPolynomial_succ.mpr hP)

end Padic

/-- A pair of irreducible discrete series of equal positive rank has at most a simple
Rankin–Selberg pole at zero, with the second argument contragredient. -/
def KPDiscretePairPole (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ) : Prop :=
  0 < n → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear n K) V) (τ' : Representation ℂ (GeneralLinear n K) W),
    τ.IsIrreducible → JacquetLanglands.IsSquareIntegrable τ →
    τ'.IsIrreducible → JacquetLanglands.IsSquareIntegrable τ' →
    ∀ (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (P : ℂ[X]),
      AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν τ (smoothContragredient τ') P →
      P.rootMultiplicity 1 ≤ 1

private theorem with_topology {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
    [CharZero F.Carrier] (S : F.TopologicalData) (r : ℕ) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.localField
    KPDiscretePairPole F.Carrier (r+1) := by
  obtain rfl := S.eq_canonicalTopologicalData
  intro _ V _ _ W _ _ τ τ' hi hq hi' hq' ψ ν P hP
  exact padic_pair F τ τ' hi hq hi' hq' ψ ν P hP

theorem kpDiscretePairPole {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {n : ℕ} : KPDiscretePairPole K n := by
  intro hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let : CharZero (CharZeroLocalField.padicField K).Carrier := inferInstanceAs (CharZero K)
  exact with_topology (CharZeroLocalField.padicField K) (CharZeroLocalField.topologicalData K) r hn

end Langlands.KazhdanPatterson

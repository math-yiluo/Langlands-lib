import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.Correspondence.RankOneAnalyticLFactor
import Langlands.Correspondence.RankOneOperationCompatibility
import Langlands.Representation.Conductor.RankOneCharacterLevel
import Langlands.Representation.RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityProof

/-! # Rank-one pair polynomials and agreement on units -/

noncomputable section
namespace Langlands.KazhdanPatterson
open RankinSelberg MeasureTheory HarmonicAnalysis GeneralLinear _root_.Polynomial
open Correspondence BaseChange ValuativeRel

/-- The degree for two rank-one representations, the second dualized, is at most
one. A positive degree forces the same scalar action on elements of order zero. -/
def KPRankOnePairDegree (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] : Prop :=
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear 1 K) V) (ρ : Representation ℂ (GeneralLinear 1 K) W),
    π.IsIrreducible → IsAdmissible π → ρ.IsIrreducible → IsAdmissible ρ →
    ∀ (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (P : ℂ[X]),
      AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π (smoothContragredient ρ) P →
      P.natDegree ≤ 1 ∧ (0 < P.natDegree → ∀ x : GeneralLinear 1 K,
        (determinantOrder K 1 x).toAdd = 0 →
        ∃ a : ℂ, (∀ v, π x v = a • v) ∧ ∀ w, ρ x w = a • w)

private theorem scalar_action {K V : Type} [Field K] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GeneralLinear 1 K) V} {χ : Kˣ →* ℂˣ}
    (e : π.Equiv (rankOneCharacter χ)) (x : GeneralLinear 1 K) (v : V) :
    π x v = (χ (determinant x) : ℂ) • v := by
  apply e.toLinearEquiv.injective
  rw [map_smul]
  exact Conductor.rankOneCharacterEquiv_apply e x v

set_option maxHeartbeats 1000000 in
private theorem rank_one_topology {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
    [CharZero F.Carrier] (S : F.TopologicalData) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.localField
    KPRankOnePairDegree F.Carrier := by
  obtain rfl := S.eq_canonicalTopologicalData
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.generalLinearTopologicalGroup 1
  intro V W _ _ _ _ π ρ hi ha hi' ha' ψ ν P hP
  obtain ⟨χ, ⟨e⟩⟩ := GodementJacquet.exists_tateCharacterModel π ha hi
  obtain ⟨η, ⟨e'⟩⟩ := GodementJacquet.exists_tateCharacterModel ρ ha' hi'
  let θ : GeneralLinear 1 F.Carrier →* ℂˣ := η.toMonoidHom.comp determinant
  have := F.canonicalGeneralLinearNonarchimedean 1
  have ho := isOpen_ker_of_continuous_complex_character θ
    (η.continuous.comp (T.generalLinearDeterminant 1).continuous)
  have hs : IsSmooth (characterRepresentation θ).dual := by
    intro ℓ
    refine ⟨⟨θ.ker, ho⟩, ?_⟩
    intro g
    change (characterRepresentation θ).dual g.val ℓ = ℓ
    apply LinearMap.ext
    intro x
    have hg : θ g.val = 1 := g.property
    change ℓ ((θ g.val⁻¹ : ℂ) • x) = ℓ x
    simp [hg]
  have ed : (smoothContragredient ρ).Equiv (rankOneCharacter (η⁻¹).toMonoidHom) :=
    ((smoothContragredientEquiv e'.symm).trans (smoothEquiv hs)).trans (scalarCharacterDualEquiv θ)
  have hP' : IsPadicSymmetricLPolynomial F ψ ν π (smoothContragredient ρ) P := hP
  rw [IsPadicSymmetricLPolynomial, ite_eq_left (Nat.le_refl 0)] at hP'
  have hpoly := hP'.unique (isPadicPairLPolynomial_of_rankOneCharacterEquiv F ψ ν
    (χ := χ) (η := η⁻¹) e.symm ed.symm)
  rw [hpoly, LocalFactor.PadicAbelian.lPolynomial]
  split_ifs with hc
  · constructor
    · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X, zero_add])
    intro _ x hx
    have hm : determinant x ∈ FML.unitGroup F.Carrier := by
      rw [← Plancherel.fieldOrderUnits_ker, MonoidHom.mem_ker]
      exact congrArg Multiplicative.ofAdd hx
    have hv : valuation F.Carrier (determinant x : F.Carrier) = 1 :=
      (Valuation.mem_unitGroup_iff _ _ _).mp hm
    have hu : T.discreteValuation (determinant x : F.Carrier) = 1 := by
      let j := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F.Carrier
      change j (valuation F.Carrier (determinant x : F.Carrier)) = 1
      rw [hv, map_one]
    have heq := (T.multiplicativeConductor_eq_zero_iff _).mp hc (determinant x) hu
    change χ (determinant x) * (η (determinant x))⁻¹ = 1 at heq
    refine ⟨(χ (determinant x) : ℂ), scalar_action e x, ?_⟩
    rw [mul_inv_eq_one.mp heq]
    exact scalar_action e' x
  · simp

theorem kpRankOnePairDegree {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] : KPRankOnePairDegree K := by
  let : CharZero (CharZeroLocalField.padicField K).Carrier := inferInstanceAs (CharZero K)
  exact rank_one_topology (CharZeroLocalField.padicField K) (CharZeroLocalField.topologicalData K)

end Langlands.KazhdanPatterson

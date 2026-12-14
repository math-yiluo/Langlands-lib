import Langlands.Covering.KazhdanPatterson.KPLinearStandardScalar

/-! # Recovering the inducing tuple from standard covering tests -/

noncomputable section

set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Correspondence Langlands.Unramified PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {P : KPPrincipalSeriesCharacter σ D ε}
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm) {z : Fin (r+1) → ℂˣ}

/-- The unramified character of the linear center attached to the tuple. -/
def kpTupleCentralCharacter (z : Fin (r+1) → ℂˣ) : Fˣ →* ℂˣ :=
  kpTransportCharacter E e (kpLatticeCharacter z (ofAdd 1))

include he he' in
theorem kpTupleCentralCharacter_integral (z : Fin (r+1) → ℂˣ) (a : Fˣ)
    (ha : GeneralLinear.scalar a ∈ integralSubgroup (FML.ringOfIntegers F) r) :
    kpTupleCentralCharacter E e z a = 1 := by
  rw [integralSubgroup_eq_entrywise, ← diagonalUnits_const_eq_scalar,
    diagonalUnits_mem_integralSubgroup_iff] at ha
  have h := FML.ord_unitGroup F a (ha 0)
  rw [kpTupleCentralCharacter, kpTransportCharacter_apply_ord E e he he' _ a (m := 0) h, zpow_zero]

include hϖ he he' hζ hn1 hH in
/-- The standard parameter of an irreducible spherical series with prescribed
power character is the unordered spectrum of that same tuple. -/
theorem IsKPTameTupleSeries.standardParameter
    (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let ρ := (P.principalSeries hn).obj.representation
    let K := kpLiftOpenSubgroup σ D
    let hK := isCompact_kpLiftOpenSubgroup hD
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ),
    ρ.IsIrreducible → ∀ (hd : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1),
      kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E = Eigenvalues.ofTuple z := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro ρ K hK _ _ μ _ ha hir hd
  let χ := kpTupleCentralCharacter E e z
  have hu := kpTupleCentralCharacter_integral E e he he' z
  have hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ := by
    rw [show χ = kpTransportCharacter E e (kpLatticeCharacter z (ofAdd 1)) from rfl,
      kpTransportCharacter_apply_ord E e he he' _ ϖ (m := 1)
        (ord_eq_one_of_isUniformizingElement hϖ), zpow_one]
  have hq := (LocalField.residueCardinality_eq e he he').trans
    E.canonicalTopologicalData.general_residueCardinality_eq
  apply eq_of_standardHeckeScalar_eq E
  intro i
  refine (kpCoverStandardParameter_spec σ μ K hK ϖ ρ ha hd E i).trans ?_
  exact (IsKPTameTupleSeries.standardValues hϖ χ hu hD hζ hn1 hA H c hH hσ E e he he'
    hP hz μ ha hir hd i).trans (kpLinearStandardValue_eq hϖ χ hu E hq z hz i)

end Langlands.KazhdanPatterson

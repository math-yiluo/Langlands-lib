import Langlands.Representation.RankinSelberg.LocalFieldSelfPairPoleStatements
import Langlands.Representation.RankinSelberg.DiscreteSelfPairSupercuspidality
import Langlands.Representation.RankinSelberg.SelfPairSupercuspidality
import Langlands.Representation.RankinSelberg.TemperedTwistSupercuspidalPoleClassification
import Langlands.Representation.Classification.TemperedBlockExhaustionProof
import Langlands.Representation.RankinSelberg.StableTwist.GammaCharacterChange
import Langlands.Representation.RankinSelberg.HighlyRamified.EssentialInput
import Langlands.Global.Factors.GLPoleRegionTransport
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.BaseChange.PadicSquareIntegrableNotInduced

/-!
# Proof: supercuspidality of tempered representations from the self-pair L-factor

Proves `LocalFieldTemperedSelfPairSupercuspidalityStatement` (JPSS 1983, (8.1), (8.2) and (8.4))
by realizing the field as a p-adic field, writing the tempered representation as a normalized
product of square-integrable blocks, and counting the roots at `1` of the self-pair
L-polynomial: each diagonal block pair contributes one, so there is a single block, which is
supercuspidal by `isSupercuspidal_of_squareIntegrable_selfPair_eval_ne_zero`. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RankinSelberg

open Classification GeneralLinear HarmonicAnalysis LocalFactor MeasureTheory _root_.Polynomial

universe u uV

section Canonical

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance temperedSelfPairTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance temperedSelfPairGroupTopology (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

set_option maxHeartbeats 1300000 in
/-- The self-pair L-polynomial of an irreducible square-integrable representation vanishes at
`X = 1`: `L(s, δ × δ̌)` has a pole at `s = 0`. -/
theorem squareIntegrable_selfPair_isRoot_one
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    (π : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F.Carrier))
    (hi : π.IsIrreducible) (hsq : F.canonicalTopologicalData.IsSquareIntegrable π.representation)
    {P : ℂ[X]}
    (hP : IsPadicRankLPolynomial F ψ ν.val π.representation
      (smoothContragredient π.representation) P) :
    P.IsRoot 1 := by
  let T := F.canonicalTopologicalData
  let δ (_ : Unit) := π
  let d (i : Unit) : SquareIntegrableSegmentParameter F T n (δ i) :=
    squareIntegrableSegmentParameter F T n hn π hi hsq
  let D := centeredSegmentBaseEulerFamily supercuspidalEqualRankLFactor ψ ν d () ()
  have hbase : (1 : ℂ) ∈ D.data.parameters := D.one_mem_iff.mpr
    (isRankContragredient_dual_of_equiv _ _
      ((d ()).positiveBase_isSupercuspidal F T).1 rfl ⟨Representation.Equiv.refl _⟩)
  have hpole : D.data.reciprocal 0 = 0 := by
    change (D.data.denominator 0)⁻¹ = 0
    rw [D.data.denominator_zero hbase, inv_zero]
  have hlen := (d ()).segment.length_pos
  let j := (d ()).segment.length - 1
  have hj : j ∈ Finset.range
      (min ((d ()).segment.length - 1) ((d ()).segment.length - 1) + 1) := by
    rw [min_self, Finset.mem_range]
    omega
  have hshift : Global.PoleComparison.blockShift
      (fun i => (d i).segment.length - 1) (fun _ => 0) () () j = 0 := by
    simp only [Global.PoleComparison.blockShift, j]
    ring
  let e := equivOfRepresentationEq
    (realPowerTwist_zero (T.determinantNorm n) π.representation).symm
  have hPt := (IsPadicRankLPolynomial.congr_equiv e (smoothContragredientEquiv e).symm).mp hP
  have heval := reciprocal_of_centeredSegment_mixedPair F ψ ν d
    (segmentHeadLFactor_of_squareIntegrable squareIntegrableLFactor squareIntegrableLFactor)
    supercuspidalEqualRankLFactor (fun _ => 0) () () hPt 0
  have hzero : (P.eval (spectralPoint T.residueCardinality 0))⁻¹ = 0 := by
    rw [heval]
    apply Finset.prod_eq_zero hj
    rw [hshift]
    simpa using hpole
  rw [inv_eq_zero] at hzero
  simpa [spectralPoint] using hzero

set_option maxHeartbeats 1600000 in
/-- JPSS 1983, (8.1), (8.2) and (8.4), at the canonical topology of a p-adic field: an
irreducible tempered representation whose self-pair L-polynomial `P` satisfies
`P.rootMultiplicity 1 ≤ 1` (at most a simple pole of `L(s, π × π̌)` at `s = 0`) and does not
vanish at `q` is supercuspidal. -/
theorem padicTemperedSelfPairSupercuspidal {k : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (k + 1) F.Carrier) V)
    (hi : π.IsIrreducible) (ht : F.canonicalTopologicalData.IsTempered π)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) {P : ℂ[X]}
    (hP : IsPadicSymmetricLPolynomial F ψ ν π (smoothContragredient π) P)
    (hm : P.rootMultiplicity 1 ≤ 1)
    (hq : P.eval (F.canonicalTopologicalData.residueCardinality : ℂ) ≠ 0) :
    IsSupercuspidal π := by
  classical
  let T := F.canonicalTopologicalData
  have hadm := ht.isAdmissible
  obtain ⟨ν₀⟩ := HighlyRamified.nonempty_selfDualHaar F ψ
  obtain ⟨l, m, hm', σ, hσ, ⟨e⟩⟩ := temperedSquareIntegrableBlockDecomposition F
    (temperedBlockExhaustion F T) k (SmoothRep.of π hadm.1) hi ht
  have hadmσ (i : Fin l) : IsAdmissible (σ i).representation := (hσ i).2.1.isAdmissible
  obtain ⟨Q, D, hQ, hD, hQD⟩ := TemperedLFactorStatement.blockShape F ψ ν₀ temperedLFactor
    (succBlockShape m hm') (succBlockShape m hm')
    (fun i => (σ i).representation) (fun j => smoothContragredient (σ j).representation)
    (fun i => (hσ i).1) (fun i => (hσ i).2.1)
    (fun j => ((σ j).isIrreducible_contragredient_iff (compactOpen_cofinal F T _)
      (hadmσ j)).mpr (hσ j).1)
    (fun j => T.isSquareIntegrable_smoothContragredient _ (hσ j).2.1)
  let ed := (smoothContragredientEquiv e).symm.trans
    (T.normalizedProductSmoothDualEquiv (succBlockShape m hm') (fun i => (σ i).representation)
      hadmσ)
  have hPQ : P = Q :=
    ((IsPadicSymmetricLPolynomial.congr_equiv e ed).mp hP).unique_of_measure hQ
  have hD0 (i j : Fin l) : (D i j).coeff 0 = 1 := (hD i j).coeff_zero
  have hdiag (i : Fin l) : 1 ≤ lPolynomialPoleOrderAtZero (D i i) :=
    (rootMultiplicity_pos (ne_zero_of_coeff_zero_eq_one (hD0 i i))).mpr
      (squareIntegrable_selfPair_isRoot_one F ψ ν₀ (Nat.succ_pos _) (σ i) (hσ i).1 (hσ i).2.1
        (hD i i))
  have hle : l ≤ 1 := by
    calc
      l = ∑ _i : Fin l, 1 := by simp
      _ ≤ ∑ i : Fin l, lPolynomialPoleOrderAtZero (D i i) :=
        Finset.sum_le_sum fun i _ => hdiag i
      _ ≤ ∑ i, ∑ j, lPolynomialPoleOrderAtZero (D i j) :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun j _ => Nat.zero_le (lPolynomialPoleOrderAtZero (D i j)))
            (Finset.mem_univ i)
      _ = lPolynomialPoleOrderAtZero P := by
        rw [hPQ, hQD, lPolynomialPoleOrderAtZero_prod_prod D hD0]
      _ ≤ 1 := hm
  obtain rfl : l = 1 := by
    rcases Nat.lt_or_ge l 1 with h | h
    · obtain rfl : l = 0 := by omega
      simp at hm'
    · omega
  have hPD : P = D 0 0 := by
    rw [hPQ, hQD, Fin.prod_univ_one, Fin.prod_univ_one]
  have hsc0 : IsSupercuspidal (σ 0).representation :=
    isSupercuspidal_of_squareIntegrable_selfPair_eval_ne_zero F ψ ν₀ (Nat.succ_pos _) (σ 0)
      (hσ 0).1 (hσ 0).2.1 (hD 0 0) (hPD ▸ hq)
  let e' := T.singleBlockNormalizedProductEquiv (succBlockShape m hm') rfl
    (fun j => (σ j).representation) (fun j => (σ j).isSmooth) 0
  exact isSupercuspidal_of_equiv (e.trans e').symm
    ((SupercuspidalLFactorCharacterization.isSupercuspidal_comp_reindex_iff F _ _).mpr hsc0)

end Canonical

section General

variable {p : ℕ} [Fact p.Prime]

/-- The canonical statement transported to arbitrary topological data of a p-adic field, with the
all-field relations of the target statement. -/
private theorem topologicalDataTemperedSelfPairSupercuspidal (F : PadicField.{u} p)
    (T : F.TopologicalData) (k : ℕ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (k + 1) F.Carrier) V),
      π.IsIrreducible → BaseChange.IsTemperedRep π →
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (P : ℂ[X]),
        AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π (smoothContragredient π) P →
        P.rootMultiplicity 1 ≤ 1 →
        P.eval ((LocalFieldData.ofInstances F.Carrier).residueCardinality : ℂ) ≠ 0 →
        GeneralLinear.IsSupercuspidal π := by
  obtain rfl := T.eq_canonicalTopologicalData
  intro V _ _ π hi ht ψ ν P hP hm hq
  exact padicTemperedSelfPairSupercuspidal F π hi ht ψ ν hP hm hq

end General

/-- Supercuspidality of tempered representations from the self-pair (JPSS 1983, (8.1), (8.2) and
(8.4)) over a nonarchimedean local field of characteristic zero. -/
theorem localFieldTemperedSelfPairSupercuspidality :
    LocalFieldTemperedSelfPairSupercuspidalityStatement.{u, uV} := by
  intro K _ _ _ _ _ n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  exact topologicalDataTemperedSelfPairSupercuspidal (CharZeroLocalField.padicField K)
    (CharZeroLocalField.topologicalData K) k

end Langlands.RankinSelberg

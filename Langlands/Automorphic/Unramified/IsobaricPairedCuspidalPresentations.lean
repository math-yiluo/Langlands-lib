import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalContragredientPresentationExistenceProof
import Langlands.Automorphic.CuspidalUnitaryContragredientExistenceProof
import Langlands.Automorphic.ContragredientSymmetry
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Automorphic.Unramified.PairSetupInitialTwist
import Langlands.Automorphic.Unramified.CyclicPrimeSingletonBaseChange
import Langlands.Global.Factors.CuspidalArchimedeanParameterExistenceProof
import Langlands.Global.Factors.CuspidalPairTwistEngineInputs

/-! # Presentations of isobaric constituent families and their duals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uF uP uI

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Unramified
open Langlands.Global.CuspidalPairFunctionalEquation Langlands.Global.HeckeFunctionalEquation
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Correspondence RankinSelberg

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

/-- A unitary cuspidal realization and its contragredient, each with a presentation
whose components are irreducible and admissible. -/
structure PairedCuspidalPresentation (F : Type uF) [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] (r : ℕ) where
  T : CuspidalOperatorRealization F r
  Td : CuspidalOperatorRealization F r
  duality : Td.realization.IsContragredientOf T.realization
  P : CuspidalSpectralPresentation.{uF, uP} T
  Pd : CuspidalSpectralPresentation.{uF, uP} Td
  hP : HasIrreducibleAdmissibleComponents P
  hPd : HasIrreducibleAdmissibleComponents Pd
  unitary : HasUnitaryCentralCharacter T
  dualUnitary : HasUnitaryCentralCharacter Td

namespace PairedCuspidalPresentation

/-- Place the dual realization first, with the original as its contragredient. -/
def dual {r : ℕ} (X : PairedCuspidalPresentation.{uF, uP} F r) :
    PairedCuspidalPresentation.{uF, uP} F r :=
  ⟨X.Td, X.T, CuspidalOperatorRealization.isContragredientOf_symm X.duality, X.Pd, X.P, X.hPd, X.hP,
    X.dualUnitary, X.unitary⟩

/-- The constituent recorded by the first presentation, with rank. -/
def constituent {r : ℕ} (X : PairedCuspidalPresentation.{uF, uP} F r) :
    PositiveRankCuspidalClass F :=
  PositiveRankCuspidalClass.ofFixedRank X.T.isoClass

/-- The multiset of the first cuspidal classes of an indexed presentation family. -/
def classData {I : Type uI} [Fintype I] {r : I → ℕ}
    (X : (i : I) → PairedCuspidalPresentation.{uF, uP} F (r i)) : IsobaricData F :=
  Finset.univ.val.map fun i => (X i).constituent

/-- The rank of the data is the sum of the constituent ranks. -/
theorem rank_classData {I : Type uI} [Fintype I] {r : I → ℕ}
    (X : (i : I) → PairedCuspidalPresentation.{uF, uP} F (r i)) :
    (classData X).rank = ∑ i, (r i + 1) := by
  simp [classData, IsobaricData.rank, Multiset.map_map, constituent,
    PositiveRankCuspidalClass.rank, PositiveRankCuspidalClass.ofFixedRank,
    PositiveRankCuspidalClass.rankIndex]

set_option maxHeartbeats 1500000 in
/-- Choose paired presentations from an isobaric spectral attachment.
The ordinary presentations retain the original spectrum at common good places. -/
theorem exists_of_attached {D : IsobaricData F} (hD : D.IsUnitary)
    {s : SpectralSystem (FinitePlace F) D.rank} (hs : D.HasSpectralSystem.{uF, uP} s) :
    ∃ (k : ℕ) (r : Fin k → ℕ)
      (X : (i : Fin k) → PairedCuspidalPresentation.{uF, uP} F (r i)),
      classData X = D ∧ (SpectralSystem.finiteSum fun i =>
        (X i).P.spectralSystem).SameEulerPolynomials s := by
  obtain ⟨k, σ, hσ, t, ht, hts⟩ := hs
  have hx (i : Fin k) : ∃ X : PairedCuspidalPresentation.{uF,uP} F (σ i).1,
      X.constituent = σ i ∧ X.P.spectralSystem.SameEulerPolynomials (t i) := by
    obtain ⟨T, Q, hT, hQ⟩ := ht i
    have hmem : σ i ∈ D := hσ ▸ Multiset.mem_map_of_mem σ (Finset.mem_univ_val i)
    have hU := hD (σ i) hmem
    change (σ i).2.toOperatorClass.IsUnitarizable at hU
    rw [← hT] at hU
    have hTunit := T.hasUnitaryCentralCharacter_of_isUnitarizable hU
    obtain ⟨P₀, hP₀⟩ := cuspidalAllLocalIrreduciblePresentationExistence F (σ i).1 T Q
    obtain ⟨P, hP⟩ : ∃ P : CuspidalSpectralPresentation.{uF, uP} T,
        HasIrreducibleAdmissibleComponents P := P₀.exists_small hP₀
    obtain ⟨Td, hdual, hTdunit⟩ := cuspidalUnitaryContragredientExistence F (σ i).1 T hTunit
    obtain ⟨Pd, hPd⟩ := cuspidalContragredientPresentationExistence.{uF, uP, uP}
      F (σ i).1 T Td hTunit hdual P
    refine ⟨⟨T, Td, hdual, P, Pd, hP, hPd, hTunit, hTdunit⟩, ?_, ?_⟩
    · change PositiveRankCuspidalClass.ofFixedRank T.isoClass = σ i
      rw [hT]
      rfl
    · rw [← hQ]
      exact P.spectralSystem_sameEulerPolynomials Q
  choose X hclass hEuler using hx
  refine ⟨k, fun i => (σ i).1, X, (Multiset.map_congr rfl fun i _ => hclass i).trans hσ, ?_⟩
  refine ((SpectralSystem.finiteSum_sameEulerPolynomials_iff _ _).mpr ?_).trans hts
  filter_upwards [Filter.eventually_all.mpr hEuler] with v hv
  intro hX ht'
  exact Finset.prod_congr rfl fun i _ => hv i
    (SpectralSystem.not_mem_exceptional _ v hX i) (SpectralSystem.not_mem_exceptional _ v ht' i)

/-- Form the global pair setup using the standard additive character and the chosen
presentations, at the two independent ranks of the constituents. -/
def pairSetup {r t : ℕ} (X : PairedCuspidalPresentation.{uF, uP} F r)
    (Y : PairedCuspidalPresentation.{uF, uP} F t) :
    AutomorphicTwistSetup.{uF, uP} (standardGlobalAdditiveCharacter F) r t := by
  let ψ := standardGlobalAdditiveCharacter F
  have hdiag : ∀ x : F, ψ (diagonal F x) = 1 := standardGlobalAdditiveCharacter_diagonal F
  have hR := exists_isRealAdditiveComponent ψ hdiag
  have hC := exists_isComplexAdditiveComponent ψ hdiag
  have hT := cuspidalArchimedeanParameterExistence F r X.T
  have hTd := cuspidalArchimedeanParameterExistence F r X.Td
  have hU := cuspidalArchimedeanParameterExistence F t Y.T
  have hUd := cuspidalArchimedeanParameterExistence F t Y.Td
  exact {
    T := X.T, T' := Y.T, Td := X.Td, Td' := Y.Td, hTd := X.duality, hTd' := Y.duality
    P := X.P, P' := Y.P, Pd := X.Pd, Pd' := Y.Pd, h := X.hP, h' := Y.hP, hd := X.hPd, hd' := Y.hPd
    additive := standardFiniteAdditiveComponent F
    additive_spec := isCanonicalFiniteAdditiveComponent_standardFiniteAdditiveComponent F
    measure := fun v => localSelfDualHaar (padicField v) (standardFiniteAdditiveComponent F v)
    measure_spec := fun v => isSelfDual_localSelfDualHaar (padicField v) (standardFiniteAdditiveComponent F v)
    aR := fun v => (hR v).choose, aR_spec := fun v => (hR v).choose_spec
    aC := fun v => (hC v).choose, aC_spec := fun v => (hC v).choose_spec
    dR := fun v => (hT.1 v).choose, dR_spec := fun v => (hT.1 v).choose_spec
    dR' := fun v => (hU.1 v).choose, dR'_spec := fun v => (hU.1 v).choose_spec
    dRd := fun v => (hTd.1 v).choose, dRd_spec := fun v => (hTd.1 v).choose_spec
    dRd' := fun v => (hUd.1 v).choose, dRd'_spec := fun v => (hUd.1 v).choose_spec
    dC := fun v => (hT.2 v).choose, dC_spec := fun v => (hT.2 v).choose_spec
    dC' := fun v => (hU.2 v).choose, dC'_spec := fun v => (hU.2 v).choose_spec
    dCd := fun v => (hTd.2 v).choose, dCd_spec := fun v => (hTd.2 v).choose_spec
    dCd' := fun v => (hUd.2 v).choose, dCd'_spec := fun v => (hUd.2 v).choose_spec
    w₀ := Classical.arbitrary _ }

end PairedCuspidalPresentation

end Langlands.Automorphic.Unramified

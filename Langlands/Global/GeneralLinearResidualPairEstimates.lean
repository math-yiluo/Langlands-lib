import Langlands.Global.GeneralLinearResidualBlockSwapFullPointClearing
import Langlands.Global.GeneralLinearResidualBlockSwapDatumPacket
import Langlands.Global.Factors.CuspidalPairFiniteLayer
import Langlands.Global.RankinSelberg.ArchimedeanIntegrals
import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphyProof

/-! # Pole bounds for arbitrary cuspidal pairs and reduction to growth at infinity -/
noncomputable section
open NumberField MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
namespace Langlands.Global.GeneralLinearResidual
open Langlands.Automorphic DiscreteHeckeIsolation InfinitePlaceFamily
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairEisenstein Oneplace
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents nonempty_finitePairFactorChoice)
open HeckeFunctionalEquation (standardGlobalAdditiveCharacter standardGlobalAdditiveCharacter_diagonal)
open private unitary_dual_of_split from Langlands.Global.GeneralLinearResidualBlockSwapLocalShift
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}

/-- The three local inputs for the global normalization. -/
theorem blockSwapLocalHolomorphyInputs : BlockSwapLocalHolomorphyInputs.{0} :=
  ⟨NormalizedIntertwining.normalizedCocycle, NormalizedIntertwining.temperedHolomorphy,
    NormalizedIntertwining.Archimedean.unitaryHolomorphy⟩

/-- A choice of units for which the normalized compact evaluations have
right quotient growth. -/
def HasPairArchimedeanGrowth (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) : Prop :=
  ∃ aR aC, HasStandardBlockSwapArchimedeanGrowth T T' aR aC

private theorem factor_conditions (D : CuspidalSpectralPresentation.{0,0} T)
    (h : HasIrreducibleAdmissibleComponents D) :
    (∀ v, (D.localFactor v).IsAdmissible) ∧
    ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v))
      (SmoothRep.representation (D.localFactor v)).asModule := by
  refine ⟨fun v => (D.presentation.localComponent_isAdmissible_iff D.finiteSlice.nonzero v).mp
    (h v).2, fun v => ?_⟩
  exact (Representation.irreducible_iff_isSimpleModule_asModule _).mp
    ((D.presentation.localComponent_isIrreducible_iff D.finiteSlice.nonzero v).mp (h v).1)

private def infiniteMeasures (i : Index F) : HarmonicAnalysis.AdditiveHaarMeasure (placeField i) := by
  cases i with
  | inl _ => exact RankinSelbergGlobal.ArchimedeanLocal.realSelfDualMeasure 1
  | inr _ => exact RankinSelbergGlobal.ArchimedeanLocal.complexSelfDualMeasure 1

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

/-- The pole profile needs only the split-centre conditions. Growth at infinity
enters separately in the right quotient continuation. -/
theorem blockSwapPointEstimates (hs : IsTrivialOnSplitCentre T)
    (hs' : IsTrivialOnSplitCentre T') (hφ : IsSection T T' φ) :
    (∀ g, HasContinuationWithPoleProfile (blockSwapPointIntegral F r t φ g)
      (IsBlockSwapSelfPair T T')) ∧
    (HasPairArchimedeanGrowth T T' → ∀ g,
      HasRightQuotientContinuation (blockSwapPointIntegral F r t φ g)) := by
  classical
  obtain ⟨D, h⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} T
  obtain ⟨P₂, h₂⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} T'
  obtain ⟨Pd, hd⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} (dualRealization T)
  obtain ⟨Dd, hd₂⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} (dualRealization T')
  obtain ⟨e⟩ := nonempty_finitePairFactorChoice (standardGlobalAdditiveCharacter F)
    (standardGlobalAdditiveCharacter_diagonal F) D P₂ Pd Dd h h₂ hd hd₂
  obtain ⟨hπ₁, hπ₁simple⟩ := factor_conditions D h
  obtain ⟨hπ₂, hπ₂simple⟩ := factor_conditions Dd hd₂
  obtain ⟨S₀, h₀⟩ := hφ.exists_isSphericalSectionOutside
  let S := S₀ ∪ D.exceptional ∪ P₂.exceptional ∪ Dd.exceptional
  have hD : D.exceptional ⊆ S := by intro x hx; simp [S, hx]
  have hP₂ : P₂.exceptional ⊆ S := by intro x hx; simp [S, hx]
  have hDd : Dd.exceptional ⊆ S := by intro x hx; simp [S, hx]
  have hsph := h₀.mono (show S₀ ⊆ S by intro x hx; simp [S, hx])
  choose μFin hhaar hμFin using fun v => exists_completion_haar_heq v (t+1) (r+1) (e.measure v)
  constructor
  · intro g
    rw [isBlockSwapSelfPair_iff]
    obtain ⟨S', hSS', hi⟩ := exists_isIntegralOutside S
      (fun _ : Unit => GeneralLinearGroupPoints.adelicHomeomorph F (r+t+2) g)
    obtain ⟨τ, hτ⟩ := blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside_full D Dd
      blockSwapLocalHolomorphyInputs hs hs' (unitary_dual_of_split hs') e S' (hD.trans hSS')
      (hP₂.trans hSS') (hDd.trans hSS') (fun v => (hd₂ v.1).1) (fun v => (hd₂ v.1).2)
      hφ (hsph.mono hSS') (fun v _ => hπ₁ v) (fun v _ => hπ₁simple v)
      (fun v _ => hπ₂ v) (fun v _ => hπ₂simple v)
      (fun v : S' => μFin v.1) (fun v => hμFin v.1) infiniteMeasures 1 1
    obtain ⟨M, hMm, hEq, hMp⟩ := hτ g (hi ())
    exact ⟨τ, M, hMm, hEq, hMp⟩
  · rintro ⟨aR, aC, hg⟩
    exact blockSwapStandardIntegral_hasRightQuotientContinuation_of_local_full D Dd hs hs'
      e S hD hP₂ hDd (fun v => (hd₂ v).1) (fun v => (hd₂ v).2) hφ hsph hπ₁ hπ₁simple
      hπ₂ hπ₂simple μFin hμFin infiniteMeasures aR aC hg

/-- All linear tests of the operator on a sufficiently far right half-plane
have the self-pair pole profile. -/
theorem exists_blockSwapLinePoleProfile (hs : IsTrivialOnSplitCentre T)
    (hs' : IsTrivialOnSplitCentre T') (hφ : IsSection T T' φ) :
    ∃ σ, HasBlockSwapIntertwiningLinePoleProfile F r t φ σ (IsBlockSwapSelfPair T T') := by
  obtain ⟨σ, hdim⟩ := exists_finiteDimensional_blockSwapIntertwiningLineSpan F r t hφ
  exact ⟨σ, blockSwapIntertwiningLinePoleProfile_of_pointwise F r t
    (blockSwapPointEstimates hs hs' hφ).1⟩

theorem HasPairArchimedeanGrowth.clearing (H : HasPairArchimedeanGrowth T T')
    (hs : IsTrivialOnSplitCentre T) (hs' : IsTrivialOnSplitCentre T') (hφ : IsSection T T' φ) :
    HasBlockSwapPointClearing T T' φ := by
  obtain ⟨hp, hq⟩ := blockSwapPointEstimates hs hs' hφ
  exact fun g => blockSwapPointIntegral_hasPairClearing F r t
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hs)
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hs') hφ g (hp g) (hq H g)

theorem HasPairArchimedeanGrowth.continuation (H : HasPairArchimedeanGrowth T T')
    (hs : IsTrivialOnSplitCentre T) (hs' : IsTrivialOnSplitCentre T') :
    HasBlockSwapDatumContinuation F r t T T' := by
  intro _ ψ hψ
  exact ⟨exists_blockSwapLinePoleProfile hs hs' hψ, (blockSwapPointEstimates hs hs' hψ).2 H⟩

end Langlands.Global.GeneralLinearResidual

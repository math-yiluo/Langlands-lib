import Langlands.Global.GeneralLinearResidualBlockSwapPairingPoleProfile
import Langlands.Global.GeneralLinearResidualBlockSwapFullPointProfile

/-! # Pole profiles of two-block intertwining pairings from full finite restrictions -/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open NumberField MeasureTheory GeneralLinearResidual
open Langlands.Automorphic (CuspidalOperatorRealization)
open Langlands.GroupScheme.GeneralLinear (groupScheme)

variable (F : Type u) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "GLG" => groupScheme (Fin N) (CommRingCat.of F)
local notation "A" => AdelicGroupPoints F GLG
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t
local notation "W" => blockSwapIntertwiningLineSpan F r t

section LocalToGlobal

open Langlands.Automorphic CuspidalPairPoles Oneplace InfinitePlaceFamily
open Langlands.Archimedean HarmonicAnalysis
open CompletionPadic (padicField)
open CuspidalPairFunctionalEquation (FinitePairFactorChoice HasIrreducibleAdmissibleComponents)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

variable {F r t} [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{u, u} T'}
  {Pd : CuspidalSpectralPresentation.{u, u} Td} {Pd₂ : CuspidalSpectralPresentation.{u, u} Td₂}

local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

set_option maxHeartbeats 1500000 in
/-- Under the rank-one local holomorphy inputs and the finite-place hypotheses, the
pole profile holds for all linear tests of the two-block operator. For each point used
in the transfer, one can enlarge the exceptional set to include its nonintegral places. -/
theorem blockSwapIntertwiningLinePoleProfile_of_local_full
    (D : CuspidalSpectralPresentation.{u, u} T)
    (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T'))
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hT' : HasUnitaryCentralCharacter (dualRealization T'))
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F)) (hD : D.exceptional ⊆ S) (hP₂ : P₂.exceptional ⊆ S)
    (hDd : Dd.exceptional ⊆ S)
    (hI : ∀ v, (Dd.localComponent v).IsIrreducible)
    (hA : ∀ v, (Dd.localComponent v).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ)
    (hπ₁ : ∀ v, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v))
      (SmoothRep.representation (D.localFactor v)).asModule)
    (hπ₂ : ∀ v, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v))
      (SmoothRep.representation (Dd.localFactor v)).asModule)
    (μFin : ∀ v : FinitePlace F, Measure (Rect v)) [∀ v, (μFin v).IsAddHaarMeasure]
    (hμFin : ∀ v, HEq (μFin v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v).canonicalTopologicalData.topology
      (@borel _ (padicField v).canonicalTopologicalData.topology) (e.measure v) (t + 1) (r + 1)))
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v} → ℝˣ)
    (aC : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v} → ℂˣ)
    {σ : ℝ} [FiniteDimensional ℂ (W φ σ)] :
    HasBlockSwapIntertwiningLinePoleProfile F r t φ σ
      (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
        (hrt ▸ T.realization) T'.realization) := by
  apply blockSwapIntertwiningLinePoleProfile_of_pointwise F r t
  intro g
  obtain ⟨S', hSS', hg⟩ := exists_isIntegralOutside S
    (fun _ : Unit => GeneralLinearGroupPoints.adelicHomeomorph F N g)
  obtain ⟨τ, hτ⟩ := blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside_full D Dd
    hloc hsT hsT' hT' e S' (hD.trans hSS') (hP₂.trans hSS') (hDd.trans hSS')
    (fun v => hI v.1) (fun v => hA v.1) hφ (hsph.mono hSS')
    (fun v _ => hπ₁ v) (fun v _ => hπ₁simple v) (fun v _ => hπ₂ v) (fun v _ => hπ₂simple v)
    (fun v : S' => μFin v.1) (fun v => hμFin v.1) μ aR aC
  obtain ⟨M, hMm, hEq, hMp⟩ := hτ g (hg ())
  exact ⟨τ, M, hMm, hEq, hMp⟩

end LocalToGlobal

end Langlands.Global.CuspidalPairEisenstein

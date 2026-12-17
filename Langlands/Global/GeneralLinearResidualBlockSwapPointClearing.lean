import Langlands.Global.GeneralLinearResidualBlockSwapLocalShift
import Langlands.Global.GeneralLinearResidualBlockSwapPointBounds
import Langlands.Global.Factors.CuspidalPairSphericalOutside

/-! # Pointwise clearing for a two-block intertwining integral from local data -/

noncomputable section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

open Langlands.Automorphic CuspidalPairPoles Oneplace InfinitePlaceFamily
open Langlands.Archimedean HarmonicAnalysis
open CompletionPadic (padicField)
open CuspidalPairFunctionalEquation (FinitePairFactorChoice HasIrreducibleAdmissibleComponents)

variable {F r t} [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{0, 0} T'}
  {Pd : CuspidalSpectralPresentation.{0, 0} Td} {Pd₂ : CuspidalSpectralPresentation.{0, 0} Td₂}

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

private theorem unitary_dual_for_clearing (hs : IsTrivialOnSplitCentre T') :
    HasUnitaryCentralCharacter (dualRealization T') := by
  have hu := cuspidalSplitCentreUnitaryCentralCharacter F t T' hs
  obtain ⟨ω, hωu, hω⟩ := HasUnitaryCentralCharacter.conjugate hu
  have hd : (dualRealization T').realization.IsContragredientOf T'.realization :=
    (cuspidalContragredientExistence F t T').choose_spec
  obtain ⟨e⟩ := (RankinSelbergGlobal.SelfPair.conjugate_isContragredientOf T' hu).nonempty_equivalence hd
  exact ⟨ω, hωu, e.hasCentralCharacter hω⟩

/-- At each output point the ordinary integral admits a holomorphic numerator with
strip bounds. The allowed denominator is `z - 1` precisely for a self-pair. -/
def HasBlockSwapPointClearing (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) (φ : AdelicGL F N → ℂ) : Prop :=
  ∀ g : A, HasPairClearing (blockSwapPointIntegral F r t φ g) (IsBlockSwapSelfPair T T')

set_option maxHeartbeats 1800000 in
/-- The exceptional sets for the local factorization can be chosen after fixing
the output point. Both the pole profile and the quotient estimate then apply. -/
theorem blockSwapPointIntegral_hasPairClearing_of_local
    (D : CuspidalSpectralPresentation.{0, 0} T)
    (Dd : CuspidalSpectralPresentation.{0, 0} (dualRealization T'))
    (hloc : BlockSwapLocalHolomorphyInputs.{0})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (hI : ∀ v, (Dd.localComponent v).IsIrreducible)
    (hA : ∀ v, (Dd.localComponent v).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hπ₁ : ∀ v, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v))
      (SmoothRep.representation (D.localFactor v)).asModule)
    (hπ₂ : ∀ v, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v))
      (SmoothRep.representation (Dd.localFactor v)).asModule)
    (μArch : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v} → ℝˣ)
    (aC : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v} → ℂˣ)
    (hg : HasStandardBlockSwapArchimedeanGrowth T T' aR aC)
    : HasBlockSwapPointClearing T T' φ := by
  classical
  obtain ⟨S₀, h₀⟩ := hφ.exists_isSphericalSectionOutside
  let S := S₀ ∪ D.exceptional ∪ P₂.exceptional ∪ Dd.exceptional
  have hD : D.exceptional ⊆ S := by intro x hx; simp [S, hx]
  have hP₂ : P₂.exceptional ⊆ S := by intro x hx; simp [S, hx]
  have hDd : Dd.exceptional ⊆ S := by intro x hx; simp [S, hx]
  have hsph := h₀.mono (show S₀ ⊆ S by intro x hx; simp [S, hx])
  choose μFin hhaar hμFin using fun v => exists_completion_haar_heq v (t+1) (r+1) (e.measure v)
  intro g
  apply blockSwapPointIntegral_hasPairClearing F r t
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hsT)
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hsT') hφ g
  · rw [isBlockSwapSelfPair_iff]
    obtain ⟨S', hSS', hi⟩ := exists_isIntegralOutside S
      (fun _ : Unit => GeneralLinearGroupPoints.adelicHomeomorph F N g)
    obtain ⟨τ, hτ⟩ := blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside D Dd
      hloc hsT hsT' (unitary_dual_for_clearing hsT') e S' (hD.trans hSS') (hP₂.trans hSS')
      (hDd.trans hSS') (fun v => hI v.1) (fun v => hA v.1) hφ (hsph.mono hSS') hspan
      (fun v _ => hπ₁ v) (fun v _ => hπ₁simple v) (fun v _ => hπ₂ v) (fun v _ => hπ₂simple v)
      (fun v : S' => μFin v.1) (fun v => hμFin v.1) μArch aR aC
    obtain ⟨M, hMm, hEq, hMp⟩ := hτ g (hi ())
    exact ⟨τ, M, hMm, hEq, hMp⟩
  · exact blockSwapStandardIntegral_hasRightQuotientContinuation_of_local D Dd hsT hsT'
      e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μFin hμFin μArch aR aC hg g

end Langlands.Global.GeneralLinearResidual

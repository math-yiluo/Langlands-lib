import Langlands.Global.GeneralLinearResidualBlockSwapPacketShift
import Langlands.Automorphic.GeneralLinearResidualTwoBlockClasses
import Batteries.Tactic.OpenPrivate

/-! # The length-two cuspidal classes in the shifted packet pairing -/

noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "Q" => StandardParabolicFamily.P (family F N) J

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G

open Langlands.Automorphic.DiscreteHeckeIsolation (blockSwapLineClass spehBlockCharacter
  blockSwapLineClass_multiset_of_residue)
open private unitary_dual_of_split from Langlands.Global.GeneralLinearResidualBlockSwapLocalShift

/-- The integrand on the imaginary axis for one Weyl class. The swap `i`
uses the continuation `M`, and all other classes use the identity pairing `c`. -/
def blockSwapImaginaryIntegrand {b m : ℕ} (i : Fin b) (D : Fin b → Fin m → ℝ)
    (M : ℂ → ℂ) (c : ℂ) (source : V[1] → ℂ) (target : V[m] → ℂ) (w : Fin b) : H → ℂ :=
  blockSwapGramLineValue (blockSwapContourWeight source target (fun j => (D w j : ℂ)) *
    (if w = i then M else fun _ => c)) 0

/-- Absolute integrability of each individual imaginary-axis term. -/
theorem integrable_blockSwapImaginaryIntegrand {b m : ℕ} (i : Fin b) (D : Fin b → Fin m → ℝ)
    {f M : ℂ → ℂ} {s : ℝ} {cond : Prop} (h : HasBlockSwapGramShift f M cond s) (c : ℂ)
    {source : V[1] → ℂ} {target : V[m] → ℂ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) source) (hus : HasCompactSupport source)
    (hv : ContDiff ℝ (⊤ : ℕ∞) target) (hvs : HasCompactSupport target) (w : Fin b) :
    Integrable (blockSwapImaginaryIntegrand i D M c source target w) := by
  unfold blockSwapImaginaryIntegrand
  split
  · exact (h.2.2 (s + 1) (by linarith) hu hus hv hvs (D w)).2.1
  · exact ((hasBlockSwapGramShift_const c).2.2 2 (by norm_num) hu hus hv hvs (D w)).2.1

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

local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
/-- From local holomorphy and growth to the packet formula. A nonzero
difference from the imaginary-axis sum forces the exact length-two Speh
classes at the residue parameter. -/
theorem exists_blockSwapPacketGramIntegrand_shift_of_local
    [Fintype (relativeWeylGroup (fam).i)]
    (D : CuspidalSpectralPresentation.{0, 0} T)
    (Dd : CuspidalSpectralPresentation.{0, 0} (dualRealization T'))
    (hloc : BlockSwapLocalHolomorphyInputs.{0})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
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
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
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
    (μArch : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v} → ℝˣ)
    (aC : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v} → ℂˣ)
    (hg : HasStandardBlockSwapArchimedeanGrowth T T' aR aC)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf std J test)
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (hc : (fam).IsCuspidalAlong J test)
    (hsφ : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ))
    (hst : IsSplitComponentEquivariant ((fam).p J) ((fam).l J) test)
    {m : ℕ} (roots : Fin m ≃ (fam).relativeSimpleRoots J) :
    ∃ (eJ : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F Q) (τ : Fin m → ℝ)
      (b : ℕ) (e : Fin b ≃ (fam).LeviMatchingWeylIndex I J) (D : Fin b → Fin m → ℝ)
      (cJ : ℝ≥0) (M : ℂ → ℂ) (u R : ℝ), 0 < cJ ∧
      (∀ y, eJ y ∈ relativeParameterSpace (F := F) ((fam).p J)) ∧
      HasBlockSwapGramShift (blockSwapCompactLeviPairingOnLine F r t φ test) M (IsBlockSwapSelfPair T T') u ∧
      ∀ σ : H, R < σ 0 → ∀ {source : V[1] → ℂ} {target : V[m] → ℂ},
        ContDiff ℝ (⊤ : ℕ∞) source → HasCompactSupport source →
        ContDiff ℝ (⊤ : ℕ∞) target → HasCompactSupport target →
        let i := e.symm (blockSwapMatchingWeylIndex F r t)
        let W := fun w => blockSwapContourWeight source target (fun j => (D w j : ℂ))
        let Y := blockSwapImaginaryIntegrand i D M (blockSwapIdentityPairing F r t φ test) source target
        let pair := blockSwapPacketGramIntegrand F r t φ test eJ σ τ source target
        let axis := (cJ : ℂ) * ∑ w, ∫ x, Y w x
        Integrable pair dG ∧ (∀ w, Integrable (Y w)) ∧
          (∫ q, pair q ∂dG) = axis + (cJ : ℂ) * conj (W i 1 * rightHalfPlanePoleNumerator M 1) ∧
          ((∫ q, pair q ∂dG) ≠ axis → r = t ∧
            Finset.univ.val.map (blockSwapLineClass T T' 1) = Finset.univ.val.map (fun j : Fin 2 =>
              (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 j)).isoClass⟩ :
                PositiveRankCuspidalClass F))) := by
  obtain ⟨s, hdim⟩ := exists_finiteDimensional_blockSwapIntertwiningLineSpan F r t hφ
  have hp := blockSwapIntertwiningLinePoleProfile_of_local D Dd hloc hsT hsT'
    (unitary_dual_of_split hsT') e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple
    μFin hμFin μArch aR aC (σ := s)
  rw [← isBlockSwapSelfPair_iff] at hp
  have hq := blockSwapStandardIntegral_hasRightQuotientContinuation_of_local D Dd hsT hsT'
    e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μFin hμFin μArch aR aC hg
  obtain ⟨eJ, τ, b, eW, dir, cJ, M, u, R, hcJ, hrel, hM, hshift⟩ :=
    exists_blockSwapPacketGramIntegrand_shift F r t
      (cuspidalSplitCentreUnitaryCentralCharacter F r T hsT)
      (cuspidalSplitCentreUnitaryCentralCharacter F t T' hsT') hφ hs ht hcφ hc hsφ hst hp hq roots
  refine ⟨eJ, τ, b, eW, dir, cJ, M, u, R, hcJ, hrel, hM, ?_⟩
  intro σ hσ source target hu hus hv hvs i W Y pair axis
  obtain ⟨hint, hEq⟩ := hshift σ hσ hu hus hv hvs
  rw [mul_add] at hEq
  have hpair : (∫ q, pair q ∂dG) = axis +
      (cJ : ℂ) * conj (W i 1 * rightHalfPlanePoleNumerator M 1) := hEq
  refine ⟨hint, integrable_blockSwapImaginaryIntegrand i dir hM
    (blockSwapIdentityPairing F r t φ test) hu hus hv hvs, hpair, ?_⟩
  intro hne
  apply blockSwapLineClass_multiset_of_residue hM
  intro hzero
  exact hne (by simpa only [hzero, mul_zero, map_zero, add_zero] using hpair)

end Langlands.Global.GeneralLinearResidual

import Langlands.Shimura.Unitary.HarrisClozelTransferDetection
import Langlands.Shimura.Unitary.HarrisClozelRealBaseRestrictedTest
import Langlands.Shimura.Unitary.HarrisClozelSpectralSelection
import Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentProof

/-! # The transferred summand in the division spectrum -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
open Langlands.Global.AdelicFunctoriality FiniteUnitary KottwitzLocal
open scoped Classical PlaceFactor
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "Inf" => InfiniteAdelicGroupPoints E Ge
local notation "regroupInf" => divisionRealBaseInfiniteEquiv (E := E) (F := F) (A := A)

variable {hCST : CentralSplitTorusCharacterStatement.{0}}
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG))
  (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
  {U : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F
    (divisionGroup (E := F) (A := A)) (.inr w))}
  {μp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A)))}
  {hU : ∀ w, IsCompact (U w : Set (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)))}
  {m : ∀ w : Global.FinitePlace F, Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))}
  [∀ w, (m w).IsHaarMeasure] {ν : Measure (InfiniteAdelicGroupPoints F (divisionGroup (E := F) (A := A)))}
  {t : Finset (Global.FinitePlace F)} {R : TraceSpectrum hG U hU m ν t}
  (X : SpectrumTest R)

variable {T hd hT hs}
local notation "test" => L2Factorization.restrictedTest F Gd U X.inf X.fin t

namespace RealBaseFactorization
variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
variable {B : DetectingFamily (divisionRealBaseSummand T D hd hT hs)}
  (W : RealBaseFactorization D T hd hT hs (fun v => (B.pair v).factor) U μp μinf)

/-- The infinite twisted trace for the regrouped summand is defined and nonzero. -/
def DetectsInfinite (φ : Inf → ℂ) : Prop :=
  ∃ hφ : Integrable φ μinf,
    IsTraceClass (integratedIsometricAction μinf W.σ W.norm W.meas φ hφ) ∧
    operatorTrace (integratedIsometricAction μinf W.σ W.norm W.meas φ hφ ∘L W.J) ≠ 0

/-- Detection on the regrouped factors gives nonzero coefficient at the original
summand in the trace decomposition over the CM field. -/
theorem exists_detected_part (s : Finset (Global.FinitePlace E)) (hsb : W.bad ⊆ s)
    (hst : ∀ w, w ∈ t ↔ w.under (𝓞 E) ∈ s)
    (φ : Inf → ℂ) (hφ : W.DetectsInfinite φ)
    (hi : X.inf = φ ∘ regroupInf) (hf : X.fin = B.division) (hx : X.twist =
      (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap)
    (ht : IsTraceClass (canonicalIntegratedAction F Gd hG test X.int ∘L X.twist)) :
    ∃ i : R.parts, R.subrep hCST i = T ∧ X.coeff i ≠ 0 := by
  obtain ⟨i, he⟩ := R.exists_subrep_eq T hT
  refine ⟨i, he, ?_⟩
  subst T
  obtain ⟨hφ, hop, hn⟩ := hφ
  rw [hx] at ht
  unfold SpectrumTest.coeff TraceSpectrum.weight
  rw [hx]
  exact W.compressionWeight_ne_zero_of_cm s hsb φ hφ hop hn t hst B.division
    (fun v _ => B.detects v) test X.int (by rw [hi, hf]) ht

end RealBaseFactorization

open Langlands.Automorphic Langlands.Automorphic.Unramified.WeakInduction
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup
variable [IsCMField F] [CompactSpace (AdeleQuotient F)] {S : CuspidalOperatorRealization F r}
  {P : CuspidalSpectralPresentation.{0, 0} S} {w : Global.FinitePlace F}

section Transfer
omit [NumberField E] [IsTotallyReal E] [IsTotallyComplex F] [Algebra E F]
  [Algebra.IsQuadraticExtension E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [FiniteDimensional E A] [Algebra E A] [IsScalarTower E F A]

/-- The local factors chosen by the trace decomposition are isomorphic to the given
constituents, so they also realize the split transfers outside the exceptional set. -/
theorem HasFiniteTransferAtPair.split_factors (h : HasFiniteTransferAtPair P T w)
    (hw : w ∈ t) (hw' : Harris.conjPlace F w ∈ t) (i : R.parts) (he : R.subrep hCST i = T) :
    letI := (R.irr i).2.1.completeSpace_coe
    ∀ p : AwayPlaces F t, IsSplitLocalTransfer (A := A) p.1
      (ModuleCat.of ℂ (P.localComponent p.1).Space) (P.localComponent p.1).representation
      (ModuleCat.of ℂ ((R.factor i).V p.1)) ((R.factor i).ρ p.1) := by
  subst T
  have := (R.irr i).2.1.completeSpace_coe
  intro p
  obtain ⟨Y, τ, hi, ha, hf, _, hj⟩ := h p.1
  obtain ⟨c, ⟨e⟩⟩ := hj (fun h => p.2 (h.symm ▸ hw)) (fun h => p.2 (h.symm ▸ hw'))
  obtain ⟨u⟩ := closedIrreducibleFiniteConstituentUniqueness F Gd hCST hG _
    (R.closedIrreducible hCST i) p.1 Y (ModuleCat.of ℂ ((R.factor i).V p.1)) τ ((R.factor i).ρ p.1)
    ⟨hi, ha, hf⟩ ⟨(R.factor i).irreducible p.1, (R.factor i).admissible p.1,
      R.localEmbedding hCST i p.1⟩
  exact ⟨c, ⟨e.trans u⟩⟩

end Transfer
end Langlands.Shimura.HarrisClozel

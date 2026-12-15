import Langlands.Shimura.Unitary.HarrisClozelDetectingFamily
import Langlands.Shimura.Unitary.HarrisClozelRealBaseSummand
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLCharts
import Langlands.Shimura.Unitary.SplitPlaceConjugatePair

/-! # Detection for the transferred summand -/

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
open Langlands.JacquetLanglands ClozelPadicPlace Langlands.QuotientIntegration AlgebraInvolution
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
attribute [local instance] subgroupBorelSpace'

open Langlands.Automorphic Langlands.Automorphic.Unramified.WeakInduction
open Langlands.Unramified Langlands.Correspondence

variable [IsCMField F] [CompactSpace (AdeleQuotient F)] {S : CuspidalOperatorRealization F r}
  {P : CuspidalSpectralPresentation.{0, 0} S}
attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

variable {hCST : CentralSplitTorusCharacterStatement.{0}}
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  {T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG)}
  {v₀ : Global.FinitePlace E} {w : Global.FinitePlace F}

/-- The finite transfer assumptions for a given division summand and presentation. -/
def HasFiniteTransferAtPair (P : CuspidalSpectralPresentation.{0, 0} S)
    (T : Subrepresentation (canonicalL2RightAction F Gd hCST hG)) (w : Global.FinitePlace F) : Prop :=
  ∀ p : Global.FinitePlace F,
    let πp := P.localComponent p
    ∃ (Y : ModuleCat ℂ) (τ : Representation ℂ (PlaceGroupPoints F Gd (.inr p)) Y),
      τ.IsIrreducible ∧ Langlands.IsAdmissible τ ∧
      (∃ f : τ.IntertwiningMap (T.toRepresentation.comp (ofPlace F Gd (.inr p))),
        Function.Injective f) ∧
      ((p = w ∨ p = Harris.conjPlace F w) → IsDivisionLocalTransfer (A := A) p
        (ModuleCat.of ℂ πp.Space) πp.representation Y τ) ∧
      (p ≠ w → p ≠ Harris.conjPlace F w → IsSplitLocalTransfer (A := A) p
        (ModuleCat.of ℂ πp.Space) πp.representation Y τ)

namespace HasFiniteTransferAtPair
variable (h : HasFiniteTransferAtPair P T w) [hw : w.asIdeal.LiesOver v₀.asIdeal]
include h

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [FiniteDimensional E A]
  [Algebra E A] [IsScalarTower E F A] in
/-- The split local transfers give all remaining finite splitting charts. -/
theorem twoPlace (hv : IsSplitPlace E F v₀) (hdiv : IsDivisionAbove (K := F) (A := A) v₀)
    (hinf : Nonempty (InfiniteAdeleRing F ⊗[F] A ≃ₐ[InfiniteAdeleRing F]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing F))) :
    IsTwoPlaceDivisionDatum A r w (Harris.conjPlace F w) := by
  refine ⟨ne_conjPlace_of_isSplitPlace v₀ hv w, hdiv w hw,
    hdiv _ (conjPlace_liesOver_of_liesOver v₀ w), ?_, hinf⟩
  intro p hp hp'
  obtain ⟨_, _, _, _, _, _, hs⟩ := h p
  exact ⟨(hs hp hp').choose⟩

omit [NumberField E] [IsTotallyReal E] [IsTotallyComplex F] [Algebra E F]
  [Algebra.IsQuadraticExtension E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [FiniteDimensional E A] [Algebra E A] [IsScalarTower E F A] hw in
/-- Only the factor at `w` is used for supercuspidality of the summand. -/
theorem supercuspidal (hsc : (P.localComponent w).IsSupercuspidal) :
    IsSupercuspidalDivisionSummand A r w T := by
  obtain ⟨Y, τ, hi, ha, he, hj, _⟩ := h w
  exact ⟨ModuleCat.of ℂ (P.localComponent w).Space, Y, (P.localComponent w).representation,
    τ, isSupercuspidal_completionRepresentation w r _ hsc, ⟨hi, ha, he⟩, hj (.inl rfl)⟩

variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
local notation "R" => divisionRealBaseSummand T D hd hT hs

/-- Choose tests for a stable transferred summand with the selection and support
conditions imposed at distinct places. -/
theorem exists_family (hv : IsSplitPlace E F v₀)
    (hqs : ∀ v : Global.FinitePlace E, v ≠ v₀ → IsQuasiSplitAt D.toSecondKindInvolution (r + 1) v)
    (hnv : HarrisClozelTwistedTraceNonvanishing)
    (hP : ∀ p, (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    (hsc : (P.localComponent w).IsSupercuspidal)
    (a : AuxiliaryRegularPlace D P) (hne : v₀ ≠ a.v.1) (u : FinitePlacesAbove F a.v.1) :
    ∃ (B : DetectingFamily R), a.RegularAt R u (B.pair a.v.1) ∧
      ∃ (Y : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints F Gd (.inr w)) Y)
        (ha : Langlands.IsAdmissible τ) (b : DivisionSelectionTests w r Measure.haar τ ha),
        B.division w = b.factors 0 := by
  have : CompleteSpace T.toSubmodule := hT.1.2.1.completeSpace_coe
  have hall (v : Global.FinitePlace E) : Nonempty (DetectingPair R v) := by
    obtain ⟨Y, τ, hi, ha, ⟨f, hf⟩, _, _⟩ := h (placeAbove F v).1
    exact (R).nonempty_detectingPair v hnv (fun hn => hqs v (fun e => hn (e.symm ▸ hv))) ha hi
      (divisionRealBaseSummand_occursAt T D hd hT hs _ hi f hf)
  obtain ⟨Y, τ, hi, ha, ⟨f, hf⟩, hj, _⟩ := h w
  obtain ⟨c, b, hc⟩ := (R).exists_detectingPair_selection v₀ w hv ha hi
    (divisionRealBaseSummand_occursAt T D hd hT hs _ hi f hf)
    (X := ModuleCat.of ℂ (P.localComponent w).Space) (P.localComponent w).representation
    (isSupercuspidal_completionRepresentation w r _ hsc) (hj (.inl rfl))
  have hu (p : FinitePlacesAbove F v₀) : u.1 ≠ p.1 := by
    intro he
    apply hne
    rw [← finitePlacesAbove_under v₀ p, ← he, finitePlacesAbove_under a.v.1 u]
  obtain ⟨Z, σ, hi', ha', ⟨g, hg⟩, _, hj'⟩ := h u.1
  obtain ⟨d, hd'⟩ := a.exists_regularAt R u (hP _).1 (hP _).2
    (divisionRealBaseSummand_occursAt T D hd hT hs _ hi' g hg)
    (hj' (hu ⟨w, hw⟩) (hu ⟨_, conjPlace_liesOver_of_liesOver v₀ w⟩))
  obtain ⟨B, he, hr⟩ := DetectingFamily.exists_prescribed a u v₀ hne ⟨w, hw⟩ c d hd' hall
  exact ⟨B, hr, Y, τ, ha, b, Subtype.ext (he.trans hc)⟩

end HasFiniteTransferAtPair
end Langlands.Shimura.HarrisClozel

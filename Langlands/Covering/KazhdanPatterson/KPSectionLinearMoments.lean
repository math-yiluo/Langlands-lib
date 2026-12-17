import Langlands.Covering.KazhdanPatterson.KPSectionLinearFiber
import Langlands.Covering.KazhdanPatterson.KPSectionCoverMoments
import Langlands.Covering.KazhdanPatterson.KPLinearCuspidalSum
import Langlands.Covering.KazhdanPatterson.KPLinearFixedType
import Langlands.Covering.KazhdanPatterson.KPLinearTestProduct
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCoordinates
import Langlands.Covering.KazhdanPatterson.KPTraceLinearSplitIntegral

/-! # Linear cuspidal moments for determinant split tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.KazhdanPatterson.KPArchRadial
open Global Global.AdelicGroupPoints GroupScheme Global.RestrictionSplitCentre
open Automorphic Automorphic.GroupSchemeFunctions TraceFormula Analysis.OperatorIdeals
open Global.PositiveRealTorus HarmonicAnalysis Hecke ProductAssembly RealReductive
open _root_.MeasureTheory.Measure NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open DiscreteHeckeIsolation GeneralLinearGroupPoints CompletionPadic JacquetLanglands
open kpTraceCentreCoordinates
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r+1))
local notation "E" => AdelicGroupPoints K GLG
local notation "T" => InfiniteAdelicGL K (r+1)
local notation "B" => FiniteAdelicGL K (r+1)
local notation "eGL" => adelicHomeomorph K (r+1)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
local notation "R" => canonicalL2BoundedRightAction hGL
local notation "q" => schemeAssembly K (r+1)
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

variable {X : Type*} (v : Global.FinitePlace K)
local notation "L" => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpLinearTestPlace v (kpTraceCompletion v) r
local notation "u" => kpTraceCompletion (K := K)
local notation "hu" => kpTraceCompletion.continuous (K := K)

/-- The selected sections are adelic tests, each with vanishing constant
terms on every two-sided slice at some finite place. -/
def HasLinearSectionTests (k : ℕ → SchwartzBruhat L → AdelicGL K (r+1) → ℂ)
    (f : X → SchwartzBruhat L) : Prop :=
  ∀ x i, IsAdelicTestFunction K GLG (k i (f x) ∘ (eGL)) ∧
    ∃ p : Global.FinitePlace K, kpTraceLinearSlices p (k i (f x) ∘ (eGL))

section Model
variable [CompactSpace (AdeleQuotient K)]

theorem linearSectionModel (S : KPLinearIndex K r) :
    HasSectionModel R j (cuspidalRealizationClosure K r S.val)
      (DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure
        K r S.val S.property).2.2.1 :=
  ⟨_,_,_,kpLinearModel S v u hu,kpLinearModel_admissible S v u hu,
    kpLinearModel_irreducible S v u hu,kpLinearTestPlace_separates S.val S.property v
      (kpTraceCompletion v) _ (kpLinearModel_component S v u hu)⟩
end Model

theorem linearSectionPlace_continuous (r : ℕ) :
    Continuous (kpLinearTestPlace v (kpTraceCompletion v) r) :=
  ((continuous_ofPlace K _ (.inr v)).comp (localGLHomeomorph K (r+1) (.inr v)).symm.continuous).comp
    (generalLinearContinuousMulEquiv (kpTraceCompletion v) (kpTraceCompletion.continuous v).1
      (kpTraceCompletion.continuous v).2 (r+1)).symm.continuous

private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable [T2Space (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  [DiscreteTopology (adelicDeterminantNormOneRational K (r+1))]
  (α : Measure ℝ≥0ˣ) [IsHaarMeasure α] (z : ℂ)

local notation "U" => fun (k : ℕ → SchwartzBruhat L → AdelicGL K (r+1) → ℂ)
  (f : X → SchwartzBruhat L) (x : X) (i : ℕ) => kpTraceNormalizedSplit d α z (k i (f x))

theorem linearSectionTrace [(δ).IsHaarMeasure] [(δ).IsMulRightInvariant]
    {k : ℕ → SchwartzBruhat L → AdelicGL K (r+1) → ℂ} {f : X → SchwartzBruhat L}
    (ht : HasLinearSectionTests v k f) :
    HasSectionTrace Measure.haar R (fun i a => k i a ∘ (eGL)) f Cusp Δ δ
      (kpTraceLinearSplitScale K r α z) ((U) k f) := by
  intro x i
  obtain ⟨hk,p,hp⟩ := ht x i
  obtain ⟨he,hc,hcusp⟩ := hp.splitOperator α z hk
  exact ⟨_,fun _ => rfl,hc,hcusp,kpTraceLinearUnitary.trace he hc⟩

private local instance : T2Space L := LocalFieldTopology.generalLinear_t2Space _ _
private local instance : LocallyCompactSpace L := LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance : TotallyDisconnectedSpace L := LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
private local instance : SecondCountableTopology L := LocalFieldTopology.generalLinear_secondCountableTopology _ _

/-- Odd powers of a linear section have quotient traces with character moments
on the canonical cuspidal Hilbert sum. -/
theorem linearSectionMoments [CompactSpace (AdeleQuotient K)]
    [(δ).IsHaarMeasure] [(δ).IsMulRightInvariant] [MeasurableSpace L] [BorelSpace L]
    (m : Measure L) [IsHaarMeasure m] [IsInvInvariant m] {J : Type*} [Fintype J]
    {k : ℕ → SchwartzBruhat L → AdelicGL K (r+1) → ℂ} {f : X → SchwartzBruhat L}
    (ht : HasLinearSectionTests v k f) (F : ℕ → T → ℂ)
    (hs : F 0 ∈ ArchimedeanGL.smoothFunctions K (r+1))
    (hF : ∀ [MeasurableSpace T] [BorelSpace T] (dm : Measure T) [IsHaarMeasure dm],
      ∃ c, IsScaledPowerFamily dm F c)
    (he : ∀ i, IsSectionExtension J j (fun a => k i a ∘ (eGL)))
    (hp : (q).HasSectionProducts (F := F) (fun i a => k i a ∘ (eGL)) f) :
    ∃ P : KPLinearIndex K r → X → ℂ, (∀ i, IsSectionCharacter m f (P i)) ∧
      HasOperatorMoments Cusp Δ δ P ((U) k f) := by
  have : SecondCountableTopology T := ArchimedeanUnitary.infiniteGL_secondCountableTopology K (r+1)
  have : LocallyCompactSpace T := (infiniteAdelicGLRealReductive K (r+1)).locallyCompactSpace
  let eB := (finiteHomeomorph K (r+1)).symm.toHomeomorph
  have : LocallyCompactSpace B := eB.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology B := eB.secondCountableTopology
  have : T2Space B := finiteAdelicGL_t2Space K (r+1)
  let : MeasurableSpace B := borel _
  have : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace T := borel _
  have : BorelSpace T := ⟨rfl⟩
  have := adelicHaarUnimodularity.2 K GLG hGL
  obtain ⟨hdm,hdb⟩ := (q).invInvariant Measure.haar Measure.haar Measure.haar
  obtain ⟨c,h⟩ := hF Measure.haar
  have hl := linearLevelSmoothing K (r+1) Measure.haar Measure.haar h hs
  let W := fun S : KPLinearIndex K r => cuspidalRealizationClosure K r S.val
  have hW (S : KPLinearIndex K r) : W S ≤ Cusp :=
    cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule K r S.val
      (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)
  have : ∀ S, CompleteSpace ((W S).comap (Cusp).subtype) := fun S =>
    ((Submodule.isClosed_topologicalClosure _).preimage (Cusp).subtypeL.continuous).completeSpace_coe
  exact restrictedSectionMoments («q» := q) («η» := Measure.haar) (ρ := R)
    (ν := Measure.haar) (hd := linearCusp_invariant K (r+1)) (norm_canonicalL2RightAction hGL)
    (continuous_canonicalL2RightAction_orbit hGL) h m hp hl (linearSectionTrace v α z ht)
    (linearSectionPlace_continuous v r) he W (kpLinearClosure_hilbertSum K r) hW
    (fun S => (DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure K r
      S.val S.property).2.2.1) (linearSectionModel v)

end Langlands.KazhdanPatterson.KPArchRadial

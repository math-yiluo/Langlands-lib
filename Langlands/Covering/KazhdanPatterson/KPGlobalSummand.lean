import Langlands.Covering.KazhdanPatterson.KPGlobalTensorTrace
import Langlands.TraceFormula.CyclicInductionAuxiliaryGlobalSummand
import Langlands.TraceFormula.CyclicAdelicTensorPadding
import Langlands.Automorphic.GeneralLinearCuspidalSummandPresentation
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Representation.Character.CornerTrace
import Langlands.Automorphic.AssociatedPresentationSpectrum

/-! # A cuspidal summand unramified outside the prescribed set -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.HarmonicAnalysis GlobalizationTensor
open scoped CategoryTheory.MonObj PlaceCompletion Classical

attribute [local instance] globalTestIsAffine globalTestSmooth
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    MeasurableSpace (FiniteLocalGL K n w) := borel _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    BorelSpace (FiniteLocalGL K n w) := ⟨rfl⟩

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

private def kpTestAt (K : Type) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (FinitePlace K)) (f : ∀ v, SchwartzBruhat (FiniteLocalGL K n v))
    (w : FinitePlace K) : SchwartzBruhat (FiniteLocalGL K n w) :=
  if w ∈ S then f w else localIntegralTest K n w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem kpFullTestFactor (K : Type) [Field K] [NumberField K] (r : ℕ)
    (S : Finset (FinitePlace K)) (f : ∀ v, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (a : ArchimedeanGL.SmoothCompactKernel K (r + 1)) (w : FinitePlace K) :
    ∃ b : AdelicGroupPoints K GLₙ → ℂ,
      (∀ g x, b (g * ofPlace K GLₙ (.inr w) x) = b g) ∧
      (fun g => kpTestAt K (r + 1) S f w (localMatrixHomeomorph K (r + 1) w
        (atPlace K GLₙ (.inr w) g)) * b g) = fullTest K (r + 1) S f a := by
  let n := r + 1
  let U := insert w S
  let F := kpTestAt K n S f
  have hw : w ∈ U := Finset.mem_insert_self _ _
  have hpad : fullTest K n U F a = fullTest K n S f a := by
    have heq : (fun v : U => F v.val) = padFiniteTensor K n (s := S) (t := U) (fun v => f v.val) := by
      funext v
      by_cases h : v.val ∈ S
      · rw [padFiniteTensor_of_mem _ _ _ _ h]
        exact ite_eq_left h
      · rw [padFiniteTensor_of_notMem _ _ _ _ h]
        exact ite_eq_right h
    have h := finiteSchwartzTest_padFiniteTensor K n (s := S) (t := U) (Finset.subset_insert w S)
      (fun v => f v.val)
    rw [← heq] at h
    funext g
    unfold fullTest adelicTestTensor
    exact congrArg (fun t : SchwartzBruhat (FiniteAdelicGL K n) =>
      ArchimedeanGL.kernelToContinuousMap K n a (AdelicGL.infinite K n
        (GeneralLinearGroupPoints.adelicHomeomorph K n g)) * t (AdelicGL.finite K n
          (GeneralLinearGroupPoints.adelicHomeomorph K n g))) h
  let t (v : FinitePlace K) (g : AdelicGroupPoints K GLₙ) :=
    F v (localMatrixHomeomorph K n v (atPlace K GLₙ (.inr v) g))
  refine ⟨fun g => (∏ v ∈ U.erase w, t v g) * fullTestOutside K n U a g, ?_, ?_⟩
  · intro g x
    dsimp only
    rw [← finitePlacePointInclusion_eq_ofPlace K n w x,
      fullTestOutside_mul_finitePlacePointInclusion K n U a w hw]
    apply congrArg (fun z : ℂ => z * fullTestOutside K n U a g)
    apply Finset.prod_congr rfl
    intro v hv
    unfold t
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K GLₙ (Finset.mem_erase.mp hv).1]
  · rw [← hpad, fullTest_eq_finitePlaceTensor]
    funext g
    change t w g * ((∏ v ∈ U.erase w, t v g) * fullTestOutside K n U a g) =
      (∏ v ∈ U, t v g) * fullTestOutside K n U a g
    rw [← mul_assoc, Finset.mul_prod_erase U (fun v => t v g) hw]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem kpIntegralFixed (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
    (R : CuspidalOperatorRealization K r) (D : CuspidalSpectralPresentation.{0, 0} R)
    (w : FinitePlace K) (ha : (D.localComponent w).IsAdmissible)
    [T2Space (FiniteLocalGL K (r + 1) w)] [LocallyCompactSpace (FiniteLocalGL K (r + 1) w)]
    [TotallyDisconnectedSpace (FiniteLocalGL K (r + 1) w)]
    (ν : Measure (FiniteLocalGL K (r + 1) w)) [ν.IsHaarMeasure]
    (hne : Character.distribution ν (D.localComponent w).representation ha (localIntegralTest K (r + 1) w) ≠ 0) :
    ∃ φ : R.realization.Space, φ ≠ 0 ∧ ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) w,
      R.realization.localRepresentation w k φ = φ := by
  let J := FiniteAdelicGL.localIntegral K (r + 1) w
  let A := D.localComponent w
  have hJ := FiniteAdelicGL.isCompact_localIntegral K (r + 1) w
  change Character.distribution ν A.representation ha (Hecke.TestFunction.subgroupIndicator J hJ) ≠ 0 at hne
  rw [Character.distribution_subgroupIndicator] at hne
  have hfix : fixedVectors A.representation J.toSubgroup ≠ ⊥ := by
    intro hz
    apply hne
    rw [hz, finrank_bot, Nat.cast_zero, mul_zero]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfix
  let j := R.realization.localSubspaceInclusion w A (D.localComponent_le_full w)
  have hj := R.realization.localSubspaceInclusion_injective w A (D.localComponent_le_full w)
  refine ⟨j x, fun h => hx0 (hj (h.trans (map_zero j).symm)), ?_⟩
  intro k hk
  rw [← j.isIntertwining]
  exact congrArg j (hx ⟨k, hk⟩)

/-- Simultaneous detection at the prescribed places and integral fixed vectors
at every other finite place, all on a single cuspidal realization. -/
def KPGlobalSummandStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
    (S : Finset (FinitePlace K)) (f : ∀ v, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (a : ArchimedeanGL.SmoothCompactKernel K (r + 1)), HasNonzeroCuspidalGlobalTestTrace K r S f a →
    ∃ (R : CuspidalOperatorRealization K r) (D : CuspidalSpectralPresentation.{0, 0} R)
      (hD : ∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible),
      HasUnitaryCentralCharacter R ∧ CuspidalPairPoles.IsTrivialOnSplitCentre R ∧
      (∀ w ∉ S, ∃ φ : R.realization.Space, φ ≠ 0 ∧ ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) w,
        R.realization.localRepresentation w k φ = φ) ∧
      ∀ w ∈ S,
        letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
        haveI : IsNonarchimedeanLocalField (w.adicCompletion K) :=
          (CompletionPadic.topologicalData w).localField
        haveI := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r + 1)
        ∃ (ν : Measure (FiniteLocalGL K (r + 1) w)) (_ : ν.IsHaarMeasure),
          Character.distribution ν (D.localComponent w).representation (hD w).2 (f w) ≠ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem kpGlobalSummand : KPGlobalSummandStatement := by
  intro K _ _ _ r S f a htest
  let T := Gm (Spec (CommRingCat.of K))
  let i : T.toGrp ⟶ GLₙ := GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
  have hG := GroupScheme.isConnectedReductive_generalLinear K (Fin (r + 1))
  let : Nonempty (Fin (r + 1)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin (r + 1)) K
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant :=
    normOneHaarRightInvariant K GLₙ hG.smooth hG.connectedSpace
  let e := splitTorus.gmIso (Spec (CommRingCat.of K))
  have hc : IsCentral i := hs.isCentralSplitTorus.2
  obtain ⟨hint, hTC, hcusp, htrace⟩ := htest
  obtain ⟨P, ⟨hPne, hPcl, hPinv, hPirr⟩, hPc, hRPtc, hRPne⟩ :=
    exists_irreducibleSummand_compressedTrace_ne_zero K GLₙ parabolicDynamic hG T i hi PUnit e hc
      (generalLinearFullAEL2CuspidalCompactness K (r + 1) parabolicDynamic hG T i hi PUnit e hc)
      Measure.haar _ hint hTC hcusp htrace
  let : CompleteSpace P := hPc
  obtain ⟨R, Φ, hΦ, hclosure⟩ := generalLinearCuspidalSummandRealization K r parabolicDynamic T i hi
    PUnit e hc P ⟨hPne, hPcl, hPinv, hPirr⟩
  have hΦP : LinearMap.range Φ ≤ P := hclosure ▸ Submodule.le_topologicalClosure _
  obtain ⟨Bs, hBi, hBa⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r R
  obtain ⟨D₀, hD₀⟩ := R.exists_presentation_of_finiteSlice Bs hBi hBa
  obtain ⟨D, hD⟩ := D₀.exists_small.{0, 0, 0} hD₀
  have hR := GlobalizationIdentification.hasUnitaryCentralCharacter_of_formClass K r parabolicDynamic
    T i hi PUnit e hc R Φ hΦ
  have hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre R := by
    intro z hz f x
    obtain ⟨b, hb, -⟩ := hΦ f
    rw [← hb]
    have hγ := DiscreteHeckeIsolation.symm_scalar_mem_positiveRationalSubgroup K r hz
    rw [positiveRationalSubgroup_eq_of_splitComponents K GLₙ
      (RestrictionSplitCentre.isSplitComponent_canonicalComponent K GLₙ) hs] at hγ
    let m := GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)
    change b (LeftCosetSpace.mk (positiveRationalSubgroup K GLₙ T i)
        (m.symm (AdelicGL.scalar K (r + 1) z * x))) =
      b (LeftCosetSpace.mk (positiveRationalSubgroup K GLₙ T i) (m.symm x))
    rw [map_mul]
    exact congrArg b (LeftCosetSpace.mk_subgroup_mul _ ⟨_, hγ⟩ _)
  have hlocal (w : FinitePlace K) :
      letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
      haveI : IsNonarchimedeanLocalField (w.adicCompletion K) :=
        (CompletionPadic.topologicalData w).localField
      haveI := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r + 1)
      ∃ (ν : Measure (FiniteLocalGL K (r + 1) w)) (_ : ν.IsHaarMeasure),
        Character.distribution ν (D.localComponent w).representation (hD w).2
          (kpTestAt K (r + 1) S f w) ≠ 0 := by
    let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
    have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
    have := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r + 1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r + 1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r + 1)
    obtain ⟨b, hb, heq⟩ := kpFullTestFactor K r S f a w
    let test (g : AdelicGroupPoints K GLₙ) := kpTestAt K (r + 1) S f w
      (localMatrixHomeomorph K (r + 1) w (atPlace K GLₙ (.inr w) g)) * b g
    change test = fullTest K (r + 1) S f a at heq
    have hint' : Integrable test (Measure.haar : Measure (AdelicGroupPoints K GLₙ)) := heq.symm ▸ hint
    have htransfer : ∀ (test' : AdelicGroupPoints K GLₙ → ℂ)
        (_ : test' = fullTest K (r + 1) S f a)
        (h : Integrable test' (Measure.haar : Measure (AdelicGroupPoints K GLₙ))),
        let A : P →L[ℂ] P := P.orthogonalProjectionOnto ∘L
          fullAEL2CuspidalIntegratedAction K GLₙ parabolicDynamic hG T i hi PUnit e hc Measure.haar
            test' h ∘L P.subtypeL
        IsTraceClass (E := P) A ∧ operatorTrace (E := P) A ≠ 0 := by
      rintro test' rfl h
      exact ⟨hRPtc, hRPne⟩
    obtain ⟨htc, hne⟩ := htransfer test heq hint'
    exact GlobalizationIdentification.exists_distribution_ne_zero_of_compressedTrace K r
      parabolicDynamic T i hi PUnit e hc P hPinv hPirr R Φ hΦ hΦP D w (hD w).1 (hD w).2
      (kpTestAt K (r + 1) S f w) b hb hint' htc hne
  refine ⟨R, D, hD, hR, hsplit, ?_, ?_⟩
  · intro w hw
    let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
    have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
    have := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r + 1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r + 1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r + 1)
    obtain ⟨ν, hν, hne⟩ := hlocal w
    rw [kpTestAt, ite_eq_right hw] at hne
    exact kpIntegralFixed K r R D w (hD w).2 ν hne
  · intro w hw
    simpa only [kpTestAt, ite_eq_left hw] using hlocal w

end Langlands.TraceFormula

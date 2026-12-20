import Langlands.Covering.KazhdanPatterson.KPGlobalTestFactors

/-! # Presenting a detected ordinary summand in local matrix coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.TraceFormula

open MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.HarmonicAnalysis GlobalizationTensor
open scoped CategoryTheory.MonObj Classical
open GeneralLinearLocalChart OperatorDeterminantSlice

attribute [local instance] globalTestIsAffine globalTestSmooth
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    MeasurableSpace (FiniteLocalGL K n w) := borel _
private local instance (K : Type) [Field K] [NumberField K] (n : ℕ) (w : FinitePlace K) :
    BorelSpace (FiniteLocalGL K n w) := ⟨rfl⟩
attribute [local instance] kpLinearFactorsCuspidalComplete
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : KPLinearIndex K r) (D : CuspidalSpectralPresentation.{0,0} S.val) (w : FinitePlace K)

private local instance (p : FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

/-- Realize the fixed line in the space of the cuspidal realization. -/
theorem kpRealizationFixed_of_line (hi : (D.localComponent w).IsIrreducible)
    (hd : (kpLinearFactors S).fixedDim w = 1) :
    ∃ φ : S.val.realization.Space, φ ≠ 0 ∧ ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) w,
      S.val.realization.localRepresentation w k φ = φ := by
  let H := (integralOpenSubgroup K r w).toSubgroup
  let A := D.localComponent w
  obtain ⟨e⟩ := kpLinearFactors_presented S D w hi
  let B := fixedVectors ((kpLinearFactors S).ρ w) H
  have : Module.Finite ℂ B := ((kpLinearFactors S).admissible w).2 (integralOpenSubgroup K r w)
  have : Nontrivial B := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℂ B from Nat.zero_lt_one.trans_eq hd.symm)
  obtain ⟨y,hy⟩ := exists_ne (0 : B)
  let x := (fixedVectorsEquiv e H).symm y
  have hx : x ≠ 0 := (fixedVectorsEquiv e H).symm.map_ne_zero_iff.mpr hy
  let j := S.val.realization.localSubspaceInclusion w A (D.localComponent_le_full w)
  have hj := S.val.realization.localSubspaceInclusion_injective w A (D.localComponent_le_full w)
  refine ⟨j x.val,fun h => hx (Subtype.ext (hj (h.trans (map_zero j).symm))),?_⟩
  intro k hk
  rw [← j.isIntertwining]
  apply congrArg j
  let c := localMatrixHomeomorph K (r+1) w
  have hk' : c.symm k ∈ H := by
    change c (c.symm k) ∈ FiniteAdelicGL.localIntegral K (r+1) w
    rwa [c.apply_symm_apply]
  have h := x.property ⟨c.symm k,hk'⟩
  change A.representation (c (c.symm k)) x.val = x.val at h
  rwa [c.apply_symm_apply] at h

theorem kpPresentedDistribution (hi : (D.localComponent w).IsIrreducible)
    (ha : (D.localComponent w).IsAdmissible)
    [T2Space (FiniteLocalGL K (r+1) w)] [LocallyCompactSpace (FiniteLocalGL K (r+1) w)]
    [TotallyDisconnectedSpace (FiniteLocalGL K (r+1) w)]
    (f : ∀ v, SchwartzBruhat (FiniteLocalGL K (r+1) v))
    (hne : Character.distribution (localHaar K r w) ((kpLinearFactors S).ρ w)
      ((kpLinearFactors S).admissible w) (kpSchemeTest f w) ≠ 0) :
    ∃ (ν : Measure (FiniteLocalGL K (r+1) w)) (_ : ν.IsHaarMeasure),
      Character.distribution ν (D.localComponent w).representation ha (f w) ≠ 0 := by
  let c := localMatrixHomeomorph K (r+1) w
  let π := (D.localComponent w).representation
  have hs := isAdmissible_comp_continuousMulEquiv π c ha
  obtain ⟨e⟩ := kpLinearFactors_presented S D w hi
  have he := Character.distribution_eq_of_equivariant (localHaar K r w) (π.comp c.toMonoidHom) hs
    ((kpLinearFactors S).ρ w) ((kpLinearFactors S).admissible w) e.toLinearEquiv
    (e.toIntertwiningMap.isIntertwining _ _)
  let := c.isHaarMeasure_map (localHaar K r w)
  refine ⟨_,c.isHaarMeasure_map (localHaar K r w),?_⟩
  have hf : Hecke.TestFunction.pullback c.symm.toHomeomorph (kpSchemeTest f w) = f w := by
    ext z
    change f w (c (c.symm z)) = f w z
    rw [c.apply_symm_apply]
  rw [← he,BaseChange.distribution_comp_equiv c _ π ha hs,hf] at hne
  exact hne

/-- The same presentation detects all finite tests and retains the infinite trace. -/
def KPGlobalTestPresentationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
    (S : Finset (FinitePlace K)) (f : ∀ v, SchwartzBruhat (FiniteLocalGL K (r + 1) v))
    (a : ArchimedeanGL.SmoothCompactKernel K (r + 1)), HasNonzeroCuspidalGlobalTestTrace K r S f a →
    ∃ (R : KPLinearIndex K r) (D : CuspidalSpectralPresentation.{0,0} R.val)
      (hD : ∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible),
      HasUnitaryCentralCharacter R.val ∧ operatorTrace (kpLinearInfiniteOperator R a) ≠ 0 ∧
      (∀ w ∉ S, ∃ φ : R.val.realization.Space, φ ≠ 0 ∧ ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) w,
        R.val.realization.localRepresentation w k φ = φ) ∧
      ∀ w ∈ S,
        letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
        haveI : IsNonarchimedeanLocalField (w.adicCompletion K) :=
          (CompletionPadic.topologicalData w).localField
        haveI := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r + 1)
        ∃ (ν : Measure (FiniteLocalGL K (r + 1) w)) (_ : ν.IsHaarMeasure),
          Character.distribution ν (D.localComponent w).representation (hD w).2 (f w) ≠ 0

theorem kpGlobalTestPresentation : KPGlobalTestPresentationStatement := by
  intro K _ _ _ r V f a h
  obtain ⟨R,hout,hA,hd⟩ := kpGlobalTestFactors K r V f a h
  obtain ⟨Bs,hBi,hBa⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r R.val
  obtain ⟨D₀,hD₀⟩ := R.val.exists_presentation_of_finiteSlice Bs hBi hBa
  obtain ⟨D,hD⟩ := D₀.exists_small.{0,0,0} hD₀
  refine ⟨R,D,hD,cuspidalSplitCentreUnitaryCentralCharacter K r R.val R.property,hA,
    fun v hv => kpRealizationFixed_of_line R D v (hD v).1 (hout v hv),?_⟩
  intro v hv
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r+1)
  exact kpPresentedDistribution R D v (hD v).1 (hD v).2 f (hd v hv)

#check KPGlobalTestPresentationStatement
end Langlands.KazhdanPatterson

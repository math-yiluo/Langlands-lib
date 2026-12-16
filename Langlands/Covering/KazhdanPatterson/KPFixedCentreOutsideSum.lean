import Langlands.Covering.KazhdanPatterson.KPFixedCentreOutsideSelectors

/-! # Isolating the prescribed outside lift in a fixed central sector -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Filter Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open Langlands.BaseChange Langlands.TraceFormula Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "M" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift C.datum)
local notation "J" => List (Fin (r+2) × Bool)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
  {V : Finset (Global.FinitePlace K)}

local notation "W" => {v // v ∉ V}
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpSplitCentreQuotientAction C.datum ν hν

/-- The finite-place lift holds at every place outside the indicated set. -/
def LiftsOutside (V : Finset (Global.FinitePlace K)) (X : Submodule ℂ H) : Prop :=
  ∀ w : {v // v ∉ V}, IsKPFinitePlaceGlobalLift hζ w.val c C.hc C.ρ C.hJ C.s C.hs
    C.ε.val C.ε.property e ν hν S X

omit [IsFiniteMeasure ν] in
theorem LiftsOutside.eventually {X : Submodule ℂ H} (h : C.LiftsOutside e S hν V X) :
    ∀ᶠ v in cofinite, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
      C.ε.val C.ε.property e ν hν S X := by
  filter_upwards [V.finite_toSet.compl_mem_cofinite] with v hv
  exact h ⟨v, hv⟩

section Traces

variable [IsTopologicalGroup (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {Γ : Subgroup (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)} {t : KPTraceCentralTest Γ}
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [DiscreteTopology Γ]
  [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)))]
  {F : ∀ i, (C.datum.localCocycle i).Extension → ℂ}
  {B : Set (Submodule ℂ (Lp ℂ 2 ν))} {a : kpTraceLinearIndex r V → ℂ} {d : ℂ}
  {T : (Lp ℂ 2 ν) →L[ℂ] (Lp ℂ 2 ν)}

/-- Vary the outside words on one system of reference factors. -/
def HasOutsideWordTraces (t : KPTraceCentralTest Γ) (dg : Measure M) [dg.IsHaarMeasure]
    [dg.IsMulRightInvariant] (F : ∀ i, (C.datum.localCocycle i).Extension → ℂ)
    (a : kpTraceLinearIndex r V → ℂ) (d : ℂ) : Prop :=
  ∀ U : ∀ w : W, J → ((C.datum.localCocycle (.inl w.val)).Extension → ℂ) →
      (C.datum.localCocycle (.inl w.val)).Extension → ℂ,
    (∀ w : W, C.IsTameWordOperator w.val (U w)) →
    HasKPSectorWordTraces hν t dg F (fun w l => U w l (F (.inl w.val))) a d

/-- Keep all contributing summands lifting outside the finite set. -/
theorem HasOutsideWordTraces.isolate
    (h : C.HasOutsideWordTraces hν t dg F a d) (hs : C.HasTameTargetsOutside e S Ω V)
    (hB : IsKPSectorExpansion hν C.ε.val Ω B)
    (hε : ∀ x, Ω ⟨inl C.datum.cocycle x, C.datum.cocycle.inl_mem_center x⟩ = C.ε.val x)
    (hw : ∀ (z : Subgroup.center C.datum.cocycle.Extension) (y : Subgroup.center M),
      q z.val = y.val → t.ω y = Ω z)
    (hT : t.RealizesCut dg π T) (ht : IsTraceClass T)
    (hp : HasKPTestProduct ((q).comp C.datum.coverMap) t.full F)
    (hF : ∀ w : W, ∀ k ∈ C.datum.liftedLevel (.inl w.val), ∀ x,
      F (.inl w.val) (k * x) = F (.inl w.val) x) :
    HasSum (fun j : B => if C.LiftsOutside e S hν V j.val then d * kpDiscreteTraceWeight B T j.val else 0)
      (a ⟨PositiveRankCuspidalClass.ofFixedRank S.isoClass, hs.1⟩) := by
  obtain ⟨U,hu⟩ := hs.selectors C e S Ω
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have hA : ∀ x : rootsOfUnity n K, x ^ n = 1 := fun x => Subtype.ext x.property
  let L := fun v => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
    C.ε.val C.ε.property e ν hν S
  exact (h U fun w => (hu w).1).select C.levels C.proj hA hB hε hw hσ hT ht hp
    ⟨_,hs.1⟩ (fun w => L w.val) (fun w => (hu w).2 hν _ (hF w)) (R := fun _ => True)
    (by ext; simp) (fun _ _ _ _ => trivial)

end Traces

variable {B : Set (Submodule ℂ (Lp ℂ 2 ν))} {d : ℂ} {T : (Lp ℂ 2 ν) →L[ℂ] (Lp ℂ 2 ν)}

omit [IsFiniteMeasure ν] in
/-- A nonzero isolated coefficient forces a contributing discrete summand
in the specified central sector lifting at every outside place. -/
theorem exists_lift_of_outside_sum {z : ℂ}
    (hB : IsKPSectorExpansion hν C.ε.val Ω B)
    (hs : HasSum (fun j : B => if C.LiftsOutside e S hν V j.val then
      d * kpDiscreteTraceWeight B T j.val else 0) z) (hz : z ≠ 0) :
    ∃ X ∈ B, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
      HasKPCentralAction ν hν Ω X ∧ C.LiftsOutside e S hν V X ∧ kpDiscreteTraceWeight B T X ≠ 0 := by
  by_contra hn
  apply hz
  refine hs.unique ?_
  have h0 : HasSum (fun _ : B => (0 : ℂ)) 0 := hasSum_zero
  apply h0.congr_fun
  intro j
  split
  · rename_i h
    have hX := hB.1 j.val j.property
    have hw : kpDiscreteTraceWeight B T j.val = 0 := by
      by_contra hw
      exact hn ⟨j.val, j.property, hX.1, hX.2, h, hw⟩
    rw [hw, mul_zero]
  · rfl

end Langlands.KazhdanPatterson.KPTraceCoverData

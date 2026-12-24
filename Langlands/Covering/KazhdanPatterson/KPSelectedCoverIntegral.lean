import Langlands.Covering.KazhdanPatterson.KPSelectedCoverProduct
import Langlands.Covering.KazhdanPatterson.KPFullTraceTest

/-! # Integrating the finite factors of the full covering operator -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.UnitaryOccurrence KPArchRadial
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open private compactPullback from Langlands.Covering.KazhdanPatterson.KPLabelConvolutionProof
open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.IsotypicTrace

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "Y" => kpFiniteAdelicCover D
local notation "Z" => (D).cocycle.Extension
variable (V : Finset (FinitePlace K))
local notation "τ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "G" => fun v : V => ((τ) v).Extension
local notation "ε" => fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "U" => kpJointTail (D).liftedLevel V
local notation "O" => kpOutsideLevel (D).liftedLevel (Set.range (selected V))
local notation "P" => kpJointCoordinates (D).liftedLevel V (fun v => C.traceLocalEquiv v.val)

private theorem selected_tail_mem (a : U) : P (a,1) ∈ O := by
  have hi (v : V) : P (a,1) (.inl v.val) = 1 := by
    rw [kpJointCoordinates.inside _ _ _ _ v]
    exact map_one _
  constructor
  · rintro (v|v)
    · by_cases h : v ∈ V
      · rw [hi ⟨v,h⟩]
        exact Subgroup.one_mem _
      · rw [kpJointCoordinates.outside _ _ _ _ ⟨v,h⟩]
        exact (a ⟨v,h⟩).property
    · exact Subgroup.one_mem _
  · rintro _ ⟨v,rfl⟩
    exact hi v

private theorem selected_tail_range (y : (D).RestrictedLocalCovers) (hy : y ∈ O) :
    ∃ a : U, C.traceFiniteMap (P (a,1)) = C.traceFiniteMap y := by
  let a : U := fun w => ⟨y (.inl w.val), hy.1 _⟩
  refine ⟨a, congrArg (D).coverMap ?_⟩
  apply RestrictedProduct.ext
  rintro (v|v)
  · rw [(D).restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces]),
        (D).restrictIn_apply_of_mem _ (by simp [kpArchimedeanPlaces])]
    by_cases h : v ∈ V
    · rw [kpJointCoordinates.inside _ _ _ _ ⟨v,h⟩, hy.2 (.inl v) ⟨⟨v,h⟩,rfl⟩]
      exact map_one _
    · rw [kpJointCoordinates.outside _ _ _ _ ⟨v,h⟩]
  · rw [(D).restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v)),
      (D).restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v))]

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpL2BoundedAction hν
local notation "ρ" => (R).comp C.traceFiniteMap
local notation "ι" => fun v : V => C.traceFiniteInclusion v.val

/-- The full quotient action of the product of the outside lifted levels. -/
def selectedTailAction : U →* H →L[ℂ] H :=
  ((R).comp (Y).subtype).comp ((C.selectedCoverMap V).comp (MonoidHom.inl _ _))

local notation "A" => C.selectedTailAction V hν

omit hfin in
private theorem selected_tail_projection : (fixedSpace ρ O).starProjection = fixedProjection A := by
  have he : fixedSpace ρ O = fixedSubspace A := by
    ext x
    constructor
    · intro hx a
      exact mem_fixedSpace.mp hx _ (C.selected_tail_mem V a)
    · intro hx
      apply mem_fixedSpace.mpr
      intro y hy
      obtain ⟨a, ha⟩ := C.selected_tail_range V y hy
      change R (C.traceFiniteMap y) x = x
      rw [← ha]
      exact hx a
  unfold fixedProjection
  exact (show ∀ (X X₂ : Submodule ℂ H) [X.HasOrthogonalProjection] [X₂.HasOrthogonalProjection],
    X = X₂ → X.starProjection = X₂.starProjection from by
      rintro X X₂ _ _ rfl
      rfl) _ _ he

local notation "jv" => fun v : V => C.traceFiniteMap.comp (C.traceFiniteInclusion v.val)
local notation "hn₀" => fun g x => (kpL2RightTranslate ν hν g).norm_map x
private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : SecondCountableTopology U := by
  have := finitePlace_countable K
  have hsc := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.2.1
  have : ∀ w : W, SecondCountableTopology ((D).liftedLevel (.inl w.val)) := fun w => by
    let := hsc (.inl w.val)
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance
private local instance : T2Space Y := by
  have := finiteAdelicGL_t2Space K (r+1)
  exact (finiteProjection_cover D C.levels C.proj).t2Space
private local instance : LocallyCompactSpace Y :=
  (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
private local instance : SecondCountableTopology Y := by
  have := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
section Measure
variable
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((τ) v) (S v)
local notation "lc" => fun v : V => (S v).locallyCompactSpace
local notation "Q" => C.selectedCoverProduct V S hV hv
local notation "hLift" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- Conversion of finite cover Haar to the product of the selected Haar measures
and the probability on the outside lifted levels, including any kernel of descent. -/
def selectedCoverMass : ℝ :=
  letI : ∀ v, TopologicalSpace ((G) v) := top
  letI : ∀ v, IsTopologicalGroup ((G) v) := tg
  letI : ∀ v, SecondCountableTopology ((G) v) := sc
  letI : ∀ v, LocallyCompactSpace ((G) v) := lc
  letI := C.compact_selectedCoverTail V hv
  (Q).scale (kpJointTailLaw U) (Measure.pi m) η

theorem selectedCoverMass_pos : 0 < C.selectedCoverMass V hv hV S η m := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, LocallyCompactSpace ((G) v) := lc
  have := C.compact_selectedCoverTail V hv
  exact (Q).scale_pos (kpJointTailLaw U) (Measure.pi m) η

include hfin in
private theorem selected_finite_integral (x : H) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    haveI : ∀ v, IsTopologicalGroup ((G) v) := tg
    haveI : ∀ v, SecondCountableTopology ((G) v) := sc
    ∀ (hc₀ : ∀ v x, Continuous fun g => R ((jv) v g) x) (u : ∀ v, SchwartzBruhat ((G) v))
      (f : Y → ℂ), Continuous f → kpJointTensorPullback (C.selectedCoverMap V) f (fun v => u v) →
    kpFiniteTestProduct m R jv hn₀ hc₀ u (fixedProjection A x) =
      (C.selectedCoverMass V hv hV S η m : ℂ) • ∫ y : Y, f y • R y.val x ∂η := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, LocallyCompactSpace ((G) v) := lc
  have := C.compact_selectedCoverTail V hv
  intro hc₀ u f hf hp
  exact (Q).test_product («A» := Z) (E := H) (B := G)
    (kpJointTailLaw U) η m (Y).subtype R hn₀
    (fun z => (continuous_kpL2RightAction_orbit hν hLift C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) z).comp continuous_subtype_val) jv hc₀
    (fun v z => (C.selectedCoverMap_single V v z).trans (C.traceFiniteMap_inclusion v.val z).symm)
    f hf hp.1 u hp.2 x

end Measure

local notation "F" => fun u => finiteCoverTensor D C.ε.val⁻¹ (C.selectedCoverFactors V u)

omit [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)] in
include hv hV in
/-- Continuity and compact support descend through the selected product. -/
theorem selectedCover_regular :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    ∀ (u : ∀ v, SchwartzBruhat ((G) v)),
    (∀ v a x, u v (inl ((τ) v) a * x) = (((ε) v).val a : ℂ)⁻¹ * u v x) →
    Continuous (F (fun v => ⇑(u v))) ∧ HasCompactSupport (F (fun v => ⇑(u v))) := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  have := C.compact_selectedCoverTail V hv
  intro u hu
  exact compactPullback (C.selectedCoverProduct V S hV hv) _ u
    (C.selectedCoverPullback V (fun v => u v) hV hv (C.selectedCoverCovariance V _ hu))

variable (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (β : Measure (InfiniteAdelicGL K (r+1))) [β.IsHaarMeasure]
local notation "s" => C.traceInfiniteMap hr h1

/-- Integrate the finite factors once on the finite adelic cover, leaving
only the integrated archimedean operator inside. -/
theorem fullTraceTest_finite (g : SmoothCompactKernel K (r+1)) (x : H) :
    letI : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
    letI : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    ∀ (m : ∀ v, Measure ((G) v)) [∀ v, (m v).IsHaarMeasure] (u : ∀ v, SchwartzBruhat ((G) v)),
    (∀ v a z, u v (inl ((τ) v) a * z) = (((ε) v).val a : ℂ)⁻¹ * u v z) →
    C.fullTraceTest hr h1 V S β ν hν m u g x =
      (C.selectedCoverMass V hv hV S η m : ℂ) • ∫ y : Y, (F (fun v => ⇑(u v))) y •
        R y.val (∫ a, g.val.val a • R (s a) x ∂β) ∂η := by
  let : ∀ v, TopologicalSpace ((G) v) := fun v => (S v).topology
  let : ∀ v, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  have : ∀ v, IsTopologicalGroup ((G) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v, SecondCountableTopology ((G) v) := fun v => localSplit_secondCountableTopology ((τ) v) (S v)
  intro m hm u hu
  let J := integratedKernel β ((R).comp s) (kpFullInfinite_unitary hν s
    (C.continuous_infinite_orbit hr h1 ν hν hfin)) g
  have hJ : Commute J (fixedProjection A) := kpJointTailSpace.commute A
    (fun a z => (kpL2RightTranslate ν hν (C.selectedCoverMap V (a,1)).val).norm_map z) J
    (kpIntegratedKernel_commute β ((R).comp s) _ g A (fun a b =>
      (C.traceInfiniteMap_commute hr h1 a _ (C.selectedCoverMap V (b,1)).property).map R))
  have hc : ∀ v z, Continuous fun y => R ((jv) v y) z := C.continuous_finite_orbit V S ν hν hfin
  let B := kpFiniteTestProduct m R jv hn₀ hc u
  change B (J ((fixedSpace ρ O).starProjection x)) = _
  rw [C.selected_tail_projection V hν]
  refine (congrArg B (DFunLike.congr_fun hJ.eq x)).trans ?_
  exact C.selected_finite_integral V hν hv hV S η m (J x) hc u _
    (C.selectedCover_regular V hv hV S u hu).1
    (C.selectedCoverPullback V (fun v => u v) hV hv (C.selectedCoverCovariance V _ hu))

end KPTraceCoverData
end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPJointCoverTail
import Langlands.Covering.KazhdanPatterson.KPJointLinearIntegral
import Langlands.Covering.KazhdanPatterson.KPJointCoverProduct
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTopology

/-! # Finite adelic integration on the genuine discrete spectrum -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
local notation "R" => kpL2BoundedAction hν
local notation "Y" => kpFiniteAdelicCover D
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "U" => kpJointTail (D).liftedLevel V
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "M" => C.jointCoverBase hν
local instance : CompleteSpace M := (C.jointCoverBase_closed hν).completeSpace_coe

private local instance : MeasurableSpace U := borel _
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : SecondCountableTopology U := by
  have := finitePlace_countable K
  have hsc := (C.tensorTopology (by decide)).2.2.2.2.1
  have : ∀ w : W, SecondCountableTopology ((D).liftedLevel (.inl w.val)) := fun w => by
    let := hsc (.inl w.val)
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance
private local instance : T2Space Y := by
  have := finiteAdelicGL_t2Space K 2
  exact (finiteProjection_cover D C.levels C.proj).t2Space
private local instance : LocallyCompactSpace Y :=
  (finiteProjection_cover D C.levels C.proj).locallyCompactSpace
private local instance : SecondCountableTopology Y := by
  have := (C.tensorTopology (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]

local notation "q" => C.jointCoverCoordinates V S hV hv
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((σ) v) (S v)
local notation "lc" => fun v : V => (S v).locallyCompactSpace

/-- Conversion of finite cover Haar to the product of the selected Haar measures
and the probability on the outside lifted levels, including any kernel of descent. -/
def jointCoverMass : ℝ :=
  letI : ∀ v, TopologicalSpace ((G) v) := top
  letI : ∀ v, IsTopologicalGroup ((G) v) := tg
  letI : ∀ v, SecondCountableTopology ((G) v) := sc
  letI : ∀ v, LocallyCompactSpace ((G) v) := lc
  letI := C.compact_jointCoverTail V hv
  (q).scale (kpJointTailLaw U) (Measure.pi m) η

theorem jointCoverMass_pos : 0 < C.jointCoverMass V hv hV S η m := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, LocallyCompactSpace ((G) v) := lc
  have := C.compact_jointCoverTail V hv
  exact (q).scale_pos (kpJointTailLaw U) (Measure.pi m) η

local notation "c" => (C.jointCoverMass V hv hV S η m : ℂ)
local notation "hc" => fun v : V => C.continuous_twisted_orbit v.val (S v) ν hν hfin
local notation "F" => fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion

include hfin in
theorem jointCoverProduct_finite (f : ∀ v : V, SchwartzBruhat ((F) v))
    (B : H →L[ℂ] H) (hb : ∀ g : Y, Commute B (R g.val)) (x : H) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    letI : ∀ v, IsTopologicalGroup ((G) v) := tg
    letI : ∀ v, SecondCountableTopology ((G) v) := sc
    ∀ u : ∀ v : V, SchwartzBruhat ((G) v),
    let t := kpJointFiniteCover C V (fun v => u v)
    kpJointFiniteData C (kpJointFiniteLinear V (fun v => f v)) t →
    kpDiscreteTestProduct («G» := G) hν m j hc
      (kpGenuineOutsideCompression hν C.ε.val j₀ (C.outsideLevel V hv) B) u x =
    c • ∫ y : Y, finiteCoverTensor D C.ε.val⁻¹ t y •
      R y.val (((M).starProjection * B * (M).starProjection) x) ∂η := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, LocallyCompactSpace ((G) v) := lc
  have := C.compact_jointCoverTail V hv
  intro u t h
  have hs := kpJointFiniteSchwartz_of_selected C V hv S f u
  have hk := ((kpJointFiniteUnits.selected C V (fun v => f v) (fun v => u v)).tensors h hs).2.1.continuous
  have hp := kpJointTensorPullback.cover C V (fun v => u v) hV hv h.2.1
  rw [C.jointCoverCompression hν V hv S B hb]
  exact (q).test_product (A := (D).cocycle.Extension) (E := H) (B := G)
    (kpJointTailLaw U) η m (Y).subtype R (fun g z => (kpL2RightTranslate ν hν g).norm_map z)
    (fun z => (continuous_kpL2RightAction_orbit hν
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs
        C.hcoeff C.hTor) C.levels C.proj (by decide : (2:ℕ) ≠ 0) (fun a => Subtype.ext a.property) z).comp
      continuous_subtype_val) j hc (C.jointCoverMap_single V) _ hk hp.1 u hp.2
    (((M).starProjection * B * (M).starProjection) x)

end Langlands.KazhdanPatterson.KPTraceCoverData

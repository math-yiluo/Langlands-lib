import Langlands.Covering.KazhdanPatterson.KPJointCoverSelected
import Langlands.Topology.LocallyProfiniteProof

/-! # Compact open subgroups fixing a joint level on the cover -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open scoped Classical
namespace kpJointOpenProduct
variable {U G Y : Type} [Group U] [Group G] [Group Y]
    [TopologicalSpace U] [TopologicalSpace G] [TopologicalSpace Y]
    [IsTopologicalGroup U] [IsTopologicalGroup G] (q : kpJointOpenProduct U G Y)

/-- The image of the full tail times an open subgroup of the selected factors. -/
def levelSubgroup (L : OpenSubgroup G) : OpenSubgroup Y where
  toSubgroup := ((⊤ : Subgroup U).prod L.toSubgroup).map q.hom
  isOpen' := by
    let J := (⊤ : Subgroup U).prod L.toSubgroup
    have hsub : (J.map q.hom : Set Y) ⊆ Set.range (Subtype.val : q.hom.range → Y) := by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨q.hom.rangeRestrict x,rfl⟩
    apply (q.isOpen.isOpenEmbedding_subtypeVal.isOpen_iff_preimage_isOpen hsub).mpr
    have hq := q.assembly.proper.isClosedMap.isQuotientMap q.assembly.proper.continuous q.assembly.onto
    apply hq.isOpen_preimage.mp
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map (f := q.hom) (H := J))
      (isOpen_univ.prod L.isOpen)

theorem compact_levelSubgroup [CompactSpace U] (L : OpenSubgroup G) (hL : IsCompact (L : Set G)) :
    IsCompact (q.levelSubgroup L : Set Y) :=
  (isCompact_univ.prod hL).image q.proper.continuous

end kpJointOpenProduct

private theorem fixed_inside {I : Type} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, Group (G i)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : (∀ i, G i) →* E →L[ℂ] E) (x : E) (g : ∀ i, G i)
    (h : ∀ i, π (Pi.mulSingle i (g i)) x = x) : π g x = x := by
  let t (s : Finset I) (i : I) : G i := if i ∈ s then g i else 1
  have hf (s : Finset I) : π (t s) x = x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show t ∅ = 1 by funext i; simp [t], map_one]
      rfl
    | @insert i s hi ih =>
      have he : t (insert i s) = Pi.mulSingle i (g i) * t s := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [t,hi]
        · simp [t,hj]
      rw [he,map_mul,mul_apply_eq_comp,ih,h]
  simpa only [show t Finset.univ = g by funext i; simp [t]] using hf Finset.univ

namespace KPTraceCoverData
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
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
local notation "X" => kpGenuineOutsideSpace hν C.ε.val j₀ (C.outsideLevel V hv)
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup

include hV hfin in
/-- A single compact open subgroup of the finite cover fixes every vector
at the given inside and outside levels. -/
theorem exists_jointCoverLevel :
    letI : ∀ v : V, TopologicalSpace ((G) v) := top
    haveI : ∀ v : V, IsTopologicalGroup ((G) v) := tg
    ∀ A : ∀ v : V, OpenSubgroup ((G) v),
    ∃ L : OpenSubgroup Y, IsCompact (L : Set Y) ∧
      ∀ y ∈ L, ∀ x ∈ kpJointFixedSpace R j X (fun p => A p), R y.val x = x := by
  let : ∀ v : V, TopologicalSpace ((G) v) := top
  have : ∀ v : V, IsTopologicalGroup ((G) v) := tg
  have : ∀ v : V, T2Space ((G) v) := fun v => (S v).t2Space
  have : ∀ v : V, LocallyCompactSpace ((G) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : V, TotallyDisconnectedSpace ((G) v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion 2
    exact (S v).totallyDisconnectedSpace
  have := C.compact_jointCoverTail V hv
  intro A
  choose L hc hL using fun v : V =>
    ((Langlands.Topology.LocallyProfiniteProof.vanDantzig ((G) v)).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ (A v).mem_nhds_one
  let B : OpenSubgroup (∀ v : V, (G) v) :=
    ⟨Subgroup.pi Set.univ (fun v => (L v).toSubgroup),
      isOpen_set_pi Set.finite_univ (fun v _ => (L v).isOpen)⟩
  have hb : IsCompact (B : Set (∀ v : V, (G) v)) := isCompact_univ_pi hc
  let q := C.jointCoverCoordinates V S hV hv
  refine ⟨q.levelSubgroup B, q.compact_levelSubgroup B hb, ?_⟩
  rintro _ ⟨⟨u,g⟩,hu,rfl⟩ x hx
  have h₀ := hx.1
  rw [C.outsideSpace_eq_jointCoverTail hν V hv S] at h₀
  let ρ := (R).comp ((Y).subtype.comp (C.jointCoverMap V))
  let σ₁ := ρ.comp (MonoidHom.inr _ _)
  have h₁ : σ₁ g x = x := by
    apply fixed_inside
    intro v
    change R (C.jointCoverMap V (1,Pi.mulSingle v (g v))).val x = x
    rw [C.jointCoverMap_single V v]
    exact hx.2 v _ (hL v (hu.2 v (Set.mem_univ v)))
  change ρ (u,g) x = x
  have he : (u,g) = (u,1) * (1,g) := by simp
  rw [he, map_mul, mul_apply_eq_comp]
  exact (congrArg (ρ (u,1)) h₁).trans (h₀.2 u)

end KPTraceCoverData
end Langlands.KazhdanPatterson

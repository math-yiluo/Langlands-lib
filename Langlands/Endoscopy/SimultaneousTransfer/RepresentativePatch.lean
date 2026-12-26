import Langlands.Endoscopy.SimultaneousTransfer.FactorVariation
import Langlands.Endoscopy.SimultaneousTransfer.RationalClassOpen

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer
universe u v z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {T : Type z} [TopologicalSpace T] {P : Type v} [TopologicalSpace P]
  {S : T → Finset P} {a : T}

/-- A compact part of the graph gives all the nearby fibers. Near each point of the
central fiber, at most one representative occurs in each sufficiently close fiber. -/
structure RepresentativePatch (S : T → Finset P) (a : T) where
  graph : Set (T × P)
  compact : IsCompact graph
  agrees : ∀ᶠ t in 𝓝 a, ∀ p, (t, p) ∈ graph ↔ p ∈ S t
  separate : ∀ j : ↥(S a), ∃ V : Set P, IsOpen V ∧ j.val ∈ V ∧
    ∀ᶠ t in 𝓝 a, (V ∩ (S t : Set P)).Subsingleton

namespace RepresentativePatch
variable [T2Space T] (K : RepresentativePatch S a)

include K in
theorem nearby (V : ↥(S a) → Set P) (ho : ∀ j, IsOpen (V j)) (hv : ∀ j, j.val ∈ V j) :
    ∀ᶠ t in 𝓝 a, ∀ p ∈ S t, ∃ j, p ∈ V j := by
  let W := ⋃ j, V j
  have hw : IsOpen W := isOpen_iUnion ho
  let B := K.graph ∩ Prod.snd ⁻¹' Wᶜ
  have hb : IsCompact B := K.compact.inter_right (hw.isClosed_compl.preimage continuous_snd)
  have hn : a ∉ Prod.fst '' B := by
    rintro ⟨⟨t,p⟩, ⟨hp,hout⟩, rfl⟩
    have hm := (K.agrees.self_of_nhds p).mp hp
    exact hout (Set.mem_iUnion.mpr ⟨⟨p,hm⟩, hv _⟩)
  filter_upwards [K.agrees, (hb.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn]
    with t ht h
  intro p hp
  by_contra he
  exact h ⟨(t,p), ⟨(ht p).mpr hp, fun hW => he (Set.mem_iUnion.mp hW)⟩, rfl⟩

include K in
theorem enumerate [T2Space P] (x : ↥(S a) → T → P) (hx : ∀ j, x j a = j.val)
    (hc : ∀ j, Continuous (x j)) (hm : ∀ j, ∀ᶠ t in 𝓝 a, x j t ∈ S t) :
    ∀ᶠ t in 𝓝 a, ∃ e : ↥(S a) ≃ ↥(S t), ∀ j, (e j).val = x j t := by
  choose V ho hv hsep using K.separate
  have inj : ∀ᶠ t in 𝓝 a, ∀ i j, x i t = x j t → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have h : x i a ≠ x j a := by simpa only [hx, Ne, Subtype.val_inj] using hij
    filter_upwards [(isClosed_eq (hc i) (hc j)).isOpen_compl.mem_nhds h] with t ht
    exact fun he => (ht he).elim
  have hin (j) : ∀ᶠ t in 𝓝 a, x j t ∈ V j :=
    (hc j).continuousAt.preimage_mem_nhds ((ho j).mem_nhds (by rw [hx]; exact hv j))
  filter_upwards [K.nearby V ho hv, inj, eventually_all.mpr hm, eventually_all.mpr hin,
    eventually_all.mpr hsep] with t hV ht hmem hinside hs
  let f : ↥(S a) → ↥(S t) := fun i => ⟨x i t, hmem i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => ht i j (congrArg Subtype.val h), ?_⟩
    intro p
    obtain ⟨i, hi⟩ := hV p.val p.property
    exact ⟨i, Subtype.ext (hs i ⟨hinside i, hmem i⟩ ⟨hi, p.property⟩)⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

end RepresentativePatch

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped CategoryTheory.MonObj PointInstances
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}

/-- Evaluate the continuous family of orbit maps at the identity coset. -/
theorem Source.FullTrack.continuous_points {x : T → Regular X.α}
    (H : X.D.FullTrack x a) : Continuous x := by
  let c := leftQuotientMap H.H 1
  have h := H.proper.continuous.snd.comp (continuous_id.prodMk (continuous_const (y := c)))
  apply Continuous.subtype_mk
  convert h using 1
  funext t
  exact (twistedSpace_conj_one (rationalTwist X.α) (x t).val).symm

namespace LocalMatching
variable [T2Space T] [LocallyCompactSpace T] (A : LocalMatching X Y)

/-- A compact graph of representatives and one local section per central representative
give the regular branch, without choosing a simultaneous enumeration in advance. -/
def branchOfPatch (a : T) (point : T → A.N.rows Y.E)
    (continuous : ContinuousAt (fun t => (point t).val) a)
    (R : ∀ d : A.N.rows Y.E, A.N.Representatives Y.E d.val)
    (K : RepresentativePatch (fun t => (R (point t)).reps) a)
    (track : ↥(R (point a)).reps → T → Regular X.α)
    (center : ∀ j, track j a = j.val)
    (mem : ∀ j, ∀ᶠ t in 𝓝 a, track j t ∈ (R (point t)).reps)
    (pairs : ∀ j, ∃ x : T → A.N.Pairs Y.E,
      (∀ᶠ t in 𝓝 a, (x t).val = ((point t).val, (track j t).val)) ∧
        Nonempty (A.A.relative.Variation x a))
    (P : ∀ j, X.D.FullTrack (track j) a) : A.Branch a :=
  A.branchOfVariation a point continuous R track center
    (K.enumerate track center (fun j => (P j).continuous_points (X := X)) mem) pairs P

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer

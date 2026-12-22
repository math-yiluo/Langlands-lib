import Langlands.Representation.Character.ProportionalSeparation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFibreZero

/-! # Locally finite integral character relations from switching places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

/-- A negative integral multiple of `χ` agrees, on tests supported in `L`,
with a sum of members of `B`, repetitions allowed. Every test, even away
from `L`, sees only finitely many nonzero traces in the sum. -/
def HasKPIntegralRelation {H : Type} [TopologicalSpace H] (L : Set H) (χ : Distribution H)
    (B : Set (Distribution H)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ (J : Type) (φ : J → Distribution H),
    (∀ j, φ j ∈ B) ∧ (∀ t, (Function.support fun j => φ j t).Finite) ∧
    ∀ t : SchwartzBruhat H, Function.support t ⊆ L → HasSum (fun j => φ j t) (-((m : ℂ) * χ t))

variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
set_option quotPrecheck false

/-- Traces in a fixed fibre are locally finite on the entire test space
and sum to zero on tests supported in `L`. -/
def HasKPFibreRelation (i : I) (w : S) (L : Set (G w)) : Prop :=
  (∀ t, (Function.support (kpFibreTrace μ π hπ i w t)).Finite) ∧
  ∀ t : SchwartzBruhat (G w), Function.support t ⊆ L → HasSum (kpFibreTrace μ π hπ i w t) 0

variable {μ π hπ ρ hρ} {a b w : S} {i : I} {L : Set (G w)}
local notation "tr" => fun v j => Character.distribution (μ v) (π j v) (hπ j v)
local notation "src" => fun v => Character.distribution (μ v) (ρ v) (hρ v)
local notation "M" => fun v j => Nonempty ((π j v).Equiv (ρ v))
local notation "E" => fun v j k => Nonempty ((π j v).Equiv (π k v))

/-- Remove the entire equivalence class at the variable place, and keep
only those remaining characters visible on the prescribed locus. -/
theorem HasKPFibreRelation.integral (h : HasKPFibreRelation μ π hπ i w L)
    (hi : (π i w).IsIrreducible) {B : Set (Distribution (G w))}
    (hB : ∀ j, (∀ v, v ≠ w → (E) v j i) → ¬ (E) w j i →
      (∃ t : SchwartzBruhat (G w), Function.support t ⊆ L ∧ (tr) w j t ≠ 0) → (tr) w j ∈ B) :
    HasKPIntegralRelation L ((tr) w i) B := by
  let P := fun j => ∀ v, v ≠ w → (E) v j i
  let A := {j | P j ∧ (E) w j i}
  have onA (j : I) (hj : j ∈ A) (t : SchwartzBruhat (G w)) :
      kpFibreTrace μ π hπ i w t j = (tr) w i t := by
    obtain ⟨hp,⟨e⟩⟩ := hj
    rw [kpFibreTrace, ite_eq_left hp, Character.distribution_eq_of_equivariant (μ w) (π j w) (hπ j w)
      (π i w) (hπ i w) e.toLinearEquiv (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x)]
  obtain ⟨g,hg⟩ := CharacterSeparation.exists_distribution_ne_zero (μ w) (hπ i w) hi
  have hA : A.Finite := (h.1 g).subset fun j hj => (onA j hj g).trans_ne hg
  let s := hA.toFinset
  have hmem (j : I) : j ∈ s ↔ j ∈ A := hA.mem_toFinset
  let J := {j | P j ∧ ¬ (E) w j i ∧
    ∃ t : SchwartzBruhat (G w), Function.support t ⊆ L ∧ (tr) w j t ≠ 0}
  refine ⟨s.card, Finset.card_pos.mpr ⟨i, (hmem i).mpr ⟨fun _ _ => ⟨.refl _⟩, ⟨.refl _⟩⟩⟩,
    J, fun j => (tr) w j.val, fun j => hB j.val j.property.1 j.property.2.1 j.property.2.2, ?_, ?_⟩
  · intro t
    refine ((h.1 t).preimage (f := (Subtype.val : J → I)) Subtype.val_injective.injOn).subset ?_
    intro j hj
    change kpFibreTrace μ π hπ i w t j.val ≠ 0
    rw [kpFibreTrace, ite_eq_left j.property.1]
    exact hj
  intro t ht
  have hs := (s.hasSum_iff_compl.mp (h.2 t ht))
  have hsum : ∑ j ∈ s, kpFibreTrace μ π hπ i w t j = (s.card : ℂ) * (tr) w i t := by
    rw [Finset.sum_congr rfl (g := fun _ => (tr) w i t)
      (fun j hj => onA j ((hmem j).mp hj) t), Finset.sum_const, nsmul_eq_mul]
  rw [hsum,zero_sub] at hs
  have hh := (hasSum_subtype_iff_indicator (s := {j | j ∉ s}) (f := kpFibreTrace μ π hπ i w t)).mp hs
  apply (hasSum_subtype_iff_indicator (s := J) (f := fun j => Character.distribution (μ w) (π j w) (hπ j w) t)).mpr
  refine hh.congr_fun fun j => ?_
  by_cases hj : j ∈ J
  · have hjs : j ∈ {x | x ∉ s} := fun hjs => hj.2.1 ((hmem j).mp hjs).2
    rw [Set.indicator_of_mem hjs,Set.indicator_of_mem hj,kpFibreTrace,ite_eq_left hj.1]
  rw [Set.indicator_of_notMem hj]
  by_cases hjs : j ∈ {x | x ∉ s}
  · rw [Set.indicator_of_mem hjs,kpFibreTrace]
    split
    · next hp =>
      by_contra hn
      exact hj ⟨hp,fun he => hjs ((hmem j).mpr ⟨hp,he⟩),t,ht,Ne.symm hn⟩
    · rfl
  rw [Set.indicator_of_notMem hjs]

variable [Fintype S] (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
  {y : SchwartzBruhat (G b)}
include hir hiρ

/-- Use a comparison with `w` free to bound the support of every trace
on the fibre, including tests meeting the singular set. -/
theorem HasKPTypeComparison.finiteFibre (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w) (hia : (M) a i) (hib : (tr) b i y ≠ 0)
    (t : SchwartzBruhat (G w)) : (Function.support (kpFibreTrace μ π hπ i w t)).Finite := by
  obtain ⟨_,T,A,B,u,x,z,rfl,_,hu,hx,hfin,ha,hr,hs⟩ := h
  have hsel (v : S) (hva : v ≠ a) (hvb : v ≠ b) :=
    (hr v hva hvb).levelSelector (μ v) (ρ v) (hρ v) (hiρ v)
      (fun j => π j v) (fun j => hπ j v) (fun j => hir j v)
  obtain ⟨k,_,hka,_⟩ := hfin.extract A B (M) u x hab hu hx hsel (fun _ => z) hs
  obtain ⟨ek⟩ := ha k hka
  obtain ⟨ei⟩ := hia
  choose f hf using fun v => CharacterSeparation.exists_distribution_ne_zero (μ v) (hπ i v) (hir i v)
  let g := Function.update f w t
  refine (hfin fun v => {g v}).subset ?_
  intro j hj
  change kpFibreTrace μ π hπ i w t j ≠ 0 at hj
  unfold kpFibreTrace at hj
  split at hj
  case isFalse => exact (hj rfl).elim
  rename_i hp
  have heq (v : S) (hv : v ≠ w) : Character.distribution (μ v) (π j v) (hπ j v) =
      Character.distribution (μ v) (π i v) (hπ i v) := by
    obtain ⟨e⟩ := hp v hv
    exact Character.distribution_eq_of_equivariant (μ v) (π j v) (hπ j v) (π i v) (hπ i v)
      e.toLinearEquiv (fun u x => LinearMap.congr_fun (e.isIntertwining' u) x)
  refine ⟨?_,?_,fun v _ _ => ⟨g v,Finset.mem_singleton_self _,?_⟩⟩
  · let e := ei.trans ek.symm
    rw [heq a haw.symm,Character.distribution_eq_of_equivariant (μ a) (π i a) (hπ i a)
      (π k a) (hπ k a) e.toLinearEquiv (fun u x => LinearMap.congr_fun (e.isIntertwining' u) x)]
    exact hka
  · rw [heq b hbw]
    exact hib
  · by_cases e : v = w
    · subst v
      simpa only [g,Function.update_self] using hj
    rw [heq v e,show g v = f v from Function.update_of_ne e _ _]
    exact hf v

/-- Switch to the comparisons with `w` as the second auxiliary place.
Adding a detecting test extends cancellation to the full locus. -/
theorem HasKPTypeComparison.fibreRelation (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w) (hia : (M) a i) (hib : (tr) b i y ≠ 0)
    (hm : ¬ (M) b i) (hiw : (M) w i)
    (hd : ∃ t : SchwartzBruhat (G w), Function.support t ⊆ L ∧ (src) w t ≠ 0)
    (hw : ∀ t : SchwartzBruhat (G w), Function.support t ⊆ L → (src) w t ≠ 0 →
      HasKPTypeComparison μ π hπ ρ hρ a w t) : HasKPFibreRelation μ π hπ i w L := by
  refine ⟨h.finiteFibre hir hiρ hab haw hbw hia hib, ?_⟩
  have zero (t : SchwartzBruhat (G w)) (ht : Function.support t ⊆ L) (hn : (src) w t ≠ 0) :=
    (hw t ht hn).zeroFibre hir hiρ haw i hia hiw ⟨b,hab,hbw,hm⟩
  intro t ht
  by_cases hn : (src) w t = 0
  · obtain ⟨u,hu,hnu⟩ := hd
    have htu : Function.support (t + u) ⊆ L := by
      intro g hg
      by_contra hg'
      have h₁ : t g = 0 := Classical.byContradiction fun h' => hg' (ht h')
      have h₂ : u g = 0 := Classical.byContradiction fun h' => hg' (hu h')
      exact hg (show t g + u g = 0 by rw [h₁,h₂,zero_add])
    have hne : (src) w (t + u) ≠ 0 := by rwa [map_add,hn,zero_add]
    exact (HasKPZeroFibre.of_add (zero _ htu hne) (zero _ hu hnu)).2
  exact (zero t ht hn).2

end Langlands.KazhdanPatterson

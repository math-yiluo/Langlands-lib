import Langlands.Covering.KazhdanPatterson.KPFixedCentreCancellation

/-! # Three distinct types in the absence of a simultaneous lift -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
set_option quotPrecheck false
local notation "tr" => fun v f i => Character.distribution (μ v) (π i v) (hπ i v) f
local notation "src" => fun v => Character.distribution (μ v) (ρ v) (hρ v)
local notation "M" => fun v i => Nonempty ((π i v).Equiv (ρ v))
local notation "E" => fun v i j => Nonempty ((π i v).Equiv (π j v))

/-- A pair of auxiliary places, with a test detecting the target at the
second place and a comparison selecting only the target at the first. -/
def HasKPTypeComparison [Fintype S] (a b : S) (y : SchwartzBruhat (G b)) : Prop :=
  (src) b y ≠ 0 ∧ ∃ (T : S → Type) (A : ∀ v, T v → ℂ)
    (B : ∀ v, T v → SchwartzBruhat (G v)) (u : T a) (t : T b) (z : ℂ),
    B b t = y ∧ z ≠ 0 ∧ A a u ≠ 0 ∧ A b t ≠ 0 ∧
    HasKPFiniteTestLists μ π hπ a b (B a u) y ∧
    (∀ i, (tr) a (B a u) i ≠ 0 → (M) a i) ∧
    (∀ v, v ≠ a → v ≠ b → HasKPTraceRealization ((src) v) ((tr) v) (A v)
      (fun f => (tr) v (B v f))) ∧
    ∀ f : ∀ v, T v, HasSum (fun i => z * ∏ v, (tr) v (B v (f v)) i) (∏ v, A v (f v))

/-- Three members are distinguished by their matches at `b` and `w`.
The first and third have identical types off `w` and a negative real
part of their trace ratio at `w`. -/
def HasKPThreeTypes (b w : S) (y : SchwartzBruhat (G b)) (t : SchwartzBruhat (G w)) : Prop :=
  ∃ i j k : I, (∀ v, v ≠ b → (M) v i) ∧ ¬ (M) b i ∧
    (∀ v, v ≠ w → (M) v j) ∧ ¬ (M) w j ∧
    (∀ v, v ≠ w → (E) v k i) ∧ ¬ (M) b k ∧ ¬ (M) w k ∧
    (tr) b y i ≠ 0 ∧ (tr) w t j ≠ 0 ∧ (tr) w t i ≠ 0 ∧ (tr) w t k ≠ 0 ∧
    ((tr) w t k / (tr) w t i).re < 0

variable {μ π hπ ρ hρ} [Fintype S]
  (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
  {a b w : S} {y : SchwartzBruhat (G b)} {t : SchwartzBruhat (G w)}
include hir hiρ

/-- Each comparison supplies a member matching away from its second place. -/
theorem HasKPTypeComparison.select (h : HasKPTypeComparison μ π hπ ρ hρ a b y) (hab : b ≠ a) :
    ∃ i : I, (∀ v, v ≠ b → (M) v i) ∧ (tr) b y i ≠ 0 := by
  obtain ⟨_,T,A,B,u,x,z,rfl,_,hu,hx,hfin,ha,hr,hs⟩ := h
  have hsel (v : S) (hva : v ≠ a) (hvb : v ≠ b) :=
    (hr v hva hvb).levelSelector (μ v) (ρ v) (hρ v) (hiρ v)
      (fun i => π i v) (fun i => hπ i v) (fun i => hir i v)
  obtain ⟨i,_,hia,hib,hfree⟩ := hfin.extract A B (M) u x hab hu hx hsel (fun _ => z) hs
  refine ⟨i,fun v hv => ?_,hib⟩
  by_cases hva : v = a
  · subst v; exact ha i hia
  exact hfree v hva hv

/-- The prescribed mismatch forces a change at the other auxiliary place. -/
theorem HasKPTypeComparison.variation (h : HasKPTypeComparison μ π hπ ρ hρ a w t)
    (haw : w ≠ a) (i : I) (hia : (M) a i) (hiw : (M) w i)
    (hm : ∃ v, v ≠ a ∧ v ≠ w ∧ ¬ (M) v i) :
    ∃ k, (∀ v, v ≠ w → (E) v k i) ∧ ¬ (M) w k ∧
      (tr) w t i ≠ 0 ∧ (tr) w t k ≠ 0 ∧ ((tr) w t k / (tr) w t i).re < 0 := by
  obtain ⟨hw,T,A,B,u,x,z,rfl,hz,hu,hx,hfin,ha,hr,hs⟩ := h
  obtain ⟨ei⟩ := hia
  obtain ⟨ew⟩ := hiw
  have htw : Character.distribution (μ w) (π i w) (hπ i w) (B w x) ≠ 0 := by
    rw [Character.distribution_eq_of_equivariant (μ w) (π i w) (hπ i w) (ρ w) (hρ w)
      ew.toLinearEquiv (fun g v => LinearMap.congr_fun (ew.isIntertwining' g) v)]
    exact hw
  have hsel (v : S) (hva : v ≠ a) (hvw : v ≠ w) :=
    (hr v hva hvw).levelSelector (μ v) (ρ v) (hρ v) (hiρ v)
      (fun i => π i v) (fun i => hπ i v) (fun i => hir i v)
  obtain ⟨j,_,hja,_⟩ := hfin.extract A B (M) u x haw hu hx hsel (fun _ => z) hs
  obtain ⟨ej⟩ := ha j hja
  have hta : Character.distribution (μ a) (π i a) (hπ i a) (B a u) ≠ 0 := by
    let f := ei.trans ej.symm
    rw [Character.distribution_eq_of_equivariant (μ a) (π i a) (hπ i a) (π j a) (hπ j a)
      f.toLinearEquiv (fun g v => LinearMap.congr_fun (f.isIntertwining' g) v)]
    exact hja
  obtain ⟨k,_,hkw,he,hne,hneg⟩ := hfin.cancellation A B u x haw hir ρ hρ hiρ hr ha hz hs i hta htw hm
  exact ⟨k,he,fun ⟨e⟩ => hne ⟨e.trans ew.symm⟩,htw,hkw,hneg⟩

/-- Swapping the second place gives a full match or three different tuples
of local types, each matching away from the two places. -/
theorem HasKPTypeComparison.alternative (hb : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hw : HasKPTypeComparison μ π hπ ρ hρ a w t) (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w) :
    (∃ i : I, ∀ v, (M) v i) ∨ HasKPThreeTypes μ π hπ ρ b w y t := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨i,hi,hib⟩ := hb.select hir hiρ hab
  obtain ⟨j,hj,hjw⟩ := hw.select hir hiρ haw
  have hni : ¬ (M) b i := fun h => hn ⟨i,fun v => by
    by_cases h' : v = b
    · subst v; exact h
    exact hi v h'⟩
  have hnj : ¬ (M) w j := fun h => hn ⟨j,fun v => by
    by_cases h' : v = w
    · subst v; exact h
    exact hj v h'⟩
  obtain ⟨k,he,hnk,hiw,hkw,hneg⟩ := hw.variation hir hiρ haw i (hi a hab.symm) (hi w hbw.symm)
    ⟨b,hab,hbw,hni⟩
  obtain ⟨e⟩ := he b hbw
  exact ⟨i,j,k,hi,hni,hj,hnj,he,fun ⟨f⟩ => hni ⟨e.symm.trans f⟩,hnk,hib,hjw,hiw,hkw,hneg⟩

end Langlands.KazhdanPatterson

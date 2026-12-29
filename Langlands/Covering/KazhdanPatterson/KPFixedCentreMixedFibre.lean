import Langlands.Covering.KazhdanPatterson.KPFixedCentreFibreRelation

/-! # Cancellation on a union of fibres -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

/-- A finite support can meet infinitely many possible classes only in
finitely many classes. It suffices to check cancellation on the classes
of indices with nonzero terms. -/
private theorem sum_classes {I J : Type} (p : I → J) (f : I → ℂ)
    (hf : (Function.support f).Finite)
    (h : ∀ i, f i ≠ 0 → HasSum ({j | p j = p i}.indicator f) 0) : HasSum f 0 := by
  have hs : HasSum f (∑' j, f j) := (summable_of_hasFiniteSupport hf).hasSum
  have hz (y : J) : (∑' j : p ⁻¹' {y}, f j.val) = 0 := by
    by_cases he : ∃ i, p i = y ∧ f i ≠ 0
    · obtain ⟨i,rfl,hi⟩ := he
      exact ((hasSum_subtype_iff_indicator (s := {j | p j = p i}) (f := f)).mpr (h i hi)).tsum_eq
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    exact fun j => Classical.byContradiction fun hn => he ⟨j.val,j.property,hn⟩
  have hh := hs.tsum_fiberwise p
  simp only [hz] at hh
  rwa [hh.unique hasSum_zero] at hs

variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
set_option quotPrecheck false

/-- Match away from `b,w` but miss `w`, and use arbitrary tests at `w`.
The place `b` is left unconstrained. -/
def kpMixedTrace (b w : S) (y : SchwartzBruhat (G b)) (t : SchwartzBruhat (G w)) (i : I) : ℂ :=
  if (∀ v, v ≠ b → v ≠ w → Nonempty ((π i v).Equiv (ρ v))) ∧ ¬ Nonempty ((π i w).Equiv (ρ w)) then
    Character.distribution (μ b) (π i b) (hπ i b) y * Character.distribution (μ w) (π i w) (hπ i w) t
  else 0

variable {μ π hπ ρ hρ} {a b w : S}
local notation "tr" => fun v j => Character.distribution (μ v) (π j v) (hπ j v)
local notation "M" => fun v j => Nonempty ((π j v).Equiv (ρ v))
local notation "E" => fun v j k => Nonempty ((π j v).Equiv (π k v))
variable [Fintype S] (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
  {y : SchwartzBruhat (G b)}
include hir hiρ

/-- Use a comparison at `a,b` to cancel all terms missing `w` but
matching everywhere outside `b,w`, without any restriction on the test
at `w`. The joint support is finite for each pair of tests. -/
theorem HasKPTypeComparison.mixed (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w) (t : SchwartzBruhat (G w)) :
    (Function.support (kpMixedTrace μ π hπ ρ b w y t)).Finite ∧
    HasSum (kpMixedTrace μ π hπ ρ b w y t) 0 := by
  obtain ⟨_,T,A,B,u,x,z,rfl,hz,hu,hx,hfin,ha,hr,hs⟩ := h
  let f := kpMixedTrace μ π hπ ρ b w (B b x) t
  let P := fun i => (∀ v, v ≠ b → v ≠ w → (M) v i) ∧ ¬ (M) w i
  have mem (j : I) (hj : f j ≠ 0) : P j ∧ (tr) b j (B b x) ≠ 0 ∧ (tr) w j t ≠ 0 := by
    unfold f kpMixedTrace at hj
    split at hj
    · next hp => exact ⟨hp,left_ne_zero_of_mul hj,right_ne_zero_of_mul hj⟩
    exact (hj rfl).elim
  have hsel (v : S) (hva : v ≠ a) (hvb : v ≠ b) :=
    (hr v hva hvb).levelSelector (μ v) (ρ v) (hρ v) (hiρ v)
      (fun j => π j v) (fun j => hπ j v) (fun j => hir j v)
  obtain ⟨k,_,hka,_⟩ := hfin.extract A B (M) u x hab hu hx hsel (fun _ => z) hs
  obtain ⟨ek⟩ := ha k hka
  have at_a (j : I) (hj : P j) : (tr) a j (B a u) ≠ 0 := by
    obtain ⟨ej⟩ := hj.1 a hab.symm haw.symm
    let e := ej.trans ek.symm
    change Character.distribution (μ a) (π j a) (hπ j a) (B a u) ≠ 0
    rw [Character.distribution_eq_of_equivariant (μ a) (π j a) (hπ j a) (π k a) (hπ k a)
      e.toLinearEquiv (fun g y => LinearMap.congr_fun (e.isIntertwining' g) y)]
    exact hka
  choose g hg using fun v => CharacterSeparation.exists_distribution_ne_zero (μ v) (hρ v) (hiρ v)
  let l := Function.update g w t
  have hf : (Function.support f).Finite := by
    refine (hfin fun v => {l v}).subset ?_
    intro j hj
    obtain ⟨hp,hb,hw⟩ := mem j hj
    refine ⟨at_a j hp,hb,fun v _ hvb => ⟨l v,Finset.mem_singleton_self _,?_⟩⟩
    by_cases h : v = w
    · subst v
      simpa only [l,Function.update_self] using hw
    obtain ⟨e⟩ := hp.1 v hvb h
    rw [show l v = g v from Function.update_of_ne h _ _,
      Character.distribution_eq_of_equivariant (μ v) (π j v) (hπ j v) (ρ v) (hρ v)
        e.toLinearEquiv (fun x y => LinearMap.congr_fun (e.isIntertwining' x) y)]
    exact hg v
  let p := fun j : I => {k | ∀ v, v ≠ b → (E) v k j}
  have same (i j : I) : p j = p i ↔ ∀ v, v ≠ b → (E) v j i := by
    constructor
    · intro e
      have hj : j ∈ p j := fun _ _ => ⟨.refl _⟩
      rw [e] at hj
      exact hj
    intro h
    ext k
    constructor
    · intro hk v hv
      obtain ⟨e⟩ := h v hv
      obtain ⟨d⟩ := hk v hv
      exact ⟨d.trans e⟩
    intro hk v hv
    obtain ⟨e⟩ := h v hv
    obtain ⟨d⟩ := hk v hv
    exact ⟨d.trans e.symm⟩
  refine ⟨hf,sum_classes p f hf ?_⟩
  intro i hi
  obtain ⟨hp,hb,_⟩ := mem i hi
  have h0 := (hfin.zeroFibre A B u x hab hir ρ hρ hiρ hr ha hz hs i (at_a i hp) hb
    ⟨w,haw,hbw.symm,hp.2⟩).2.mul_right ((tr) w i t)
  rw [zero_mul] at h0
  refine h0.congr_fun fun j => ?_
  by_cases he : p j = p i
  · have hji := (same i j).mp he
    obtain ⟨e⟩ := hji w hbw.symm
    have hj : P j := by
      constructor
      · intro v hvb hvw
        obtain ⟨d⟩ := hji v hvb
        obtain ⟨q⟩ := hp.1 v hvb hvw
        exact ⟨d.trans q⟩
      rintro ⟨q⟩
      exact hp.2 ⟨e.symm.trans q⟩
    rw [Set.indicator_of_mem (show j ∈ {k | p k = p i} from he),kpFibreTrace,ite_eq_left hji]
    unfold f kpMixedTrace
    rw [ite_eq_left hj,Character.distribution_eq_of_equivariant (μ w) (π j w) (hπ j w) (π i w) (hπ i w)
      e.toLinearEquiv (fun x y => LinearMap.congr_fun (e.isIntertwining' x) y)]
  rw [Set.indicator_of_notMem (show j ∉ {k | p k = p i} from he),kpFibreTrace,
    ite_eq_right (mt (same i j).mpr he),zero_mul]

end Langlands.KazhdanPatterson

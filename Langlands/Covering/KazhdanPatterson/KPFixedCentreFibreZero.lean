import Langlands.Covering.KazhdanPatterson.KPFixedCentreThreeTypes

/-! # The zero distribution on a fibre of fixed local types -/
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
/-- The character at `b`, extended by zero off the fibre of `i` under
restriction of the family of local types to all places except `b`. -/
def kpFibreTrace (i : I) (b : S) (y : SchwartzBruhat (G b)) (j : I) : ℂ :=
  if ∀ v, v ≠ b → Nonempty ((π j v).Equiv (π i v)) then
    Character.distribution (μ b) (π j b) (hπ j b) y
  else 0

/-- Only finitely many copies in the fibre contribute to this test,
and their traces sum to zero, counting each copy once. -/
def HasKPZeroFibre (i : I) (b : S) (y : SchwartzBruhat (G b)) : Prop :=
  (Function.support (kpFibreTrace μ π hπ i b y)).Finite ∧ HasSum (kpFibreTrace μ π hπ i b y) 0

variable {μ π hπ ρ hρ}

theorem HasKPZeroFibre.of_add {i : I} {b : S} {y t : SchwartzBruhat (G b)}
    (hs : HasKPZeroFibre μ π hπ i b (y + t)) (ht : HasKPZeroFibre μ π hπ i b t) :
    HasKPZeroFibre μ π hπ i b y := by
  have eq : kpFibreTrace μ π hπ i b y = fun j =>
      kpFibreTrace μ π hπ i b (y + t) j - kpFibreTrace μ π hπ i b t j := by
    funext j
    unfold kpFibreTrace
    split <;> simp [map_add]
  unfold HasKPZeroFibre
  rw [eq]
  refine ⟨(hs.1.union ht.1).subset ?_, by simpa only [sub_zero] using hs.2.sub ht.2⟩
  intro j hj
  by_contra hn
  simp only [Set.mem_union,Function.mem_support,not_or,not_not] at hn
  exact hj (by simp only [hn.1,hn.2,sub_zero])

section
variable {T : S → Type} (A : ∀ v, T v → ℂ) (B : ∀ v, T v → SchwartzBruhat (G v))
    {a b : S} (u : T a) (y : T b)
local notation "tr" => fun v f i => Character.distribution (μ v) (π i v) (hπ i v) f
local notation "C" => fun v t => (tr) v (B v t)

/-- A free mismatch kills the source product after selection. The common
factor of the surviving summands can then be cancelled. -/
theorem HasKPFiniteTestLists.zeroFibre [Fintype S] (hab : b ≠ a)
    (h : HasKPFiniteTestLists μ π hπ a b (B a u) (B b y))
    (hir : ∀ i v, (π i v).IsIrreducible)
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
    (hiρ : ∀ v, (ρ v).IsIrreducible)
    (hr : ∀ v, v ≠ a → v ≠ b → HasKPTraceRealization
      (fun f => Character.distribution (μ v) (ρ v) (hρ v) f) ((tr) v) (A v) ((C) v))
    (ha : ∀ j, (C) a u j ≠ 0 → Nonempty ((π j a).Equiv (ρ a)))
    {z : ℂ} (hz : z ≠ 0)
    (hs : ∀ t : ∀ v, T v, HasSum (fun i => z * ∏ v, (C) v (t v) i) (∏ v, A v (t v)))
    (i : I) (hu : (C) a u i ≠ 0) (hy : (C) b y i ≠ 0)
    (hm : ∃ v, v ≠ a ∧ v ≠ b ∧ ¬ Nonempty ((π i v).Equiv (ρ v))) :
    HasKPZeroFibre μ π hπ i b (B b y) := by
  let P := fun v (j : I) => Nonempty ((π j v).Equiv (π i v))
  let D := fun v (t : T v) => kpMismatchIndicator
    (v = a ∨ v = b ∨ Nonempty ((π i v).Equiv (ρ v))) (A v t)
  have hsel (v : S) (hva : v ≠ a) (hvb : v ≠ b) :
      HasKPLevelSelector ((tr) v) (D v) ((C) v) (P v) := by
    have hd : D v = fun t => kpMismatchIndicator (Nonempty ((π i v).Equiv (ρ v))) (A v t) := by
      simp only [D,hva,hvb,false_or]
    rw [hd]
    exact (hr v hva hvb).memberSelector (μ v) (ρ v) (hρ v) (hiρ v) (fun j => π j v)
      (fun j => hπ j v) (fun j => hir j v) i
  obtain ⟨t,_,htb,ht,hfin,he⟩ := h.isolate D B P u y hab (by simp [D,kpMismatchIndicator])
    (by simp [D,kpMismatchIndicator]) hsel
  obtain ⟨v,hva,hvb,hne⟩ := hm
  have hv : A v (t v) = 0 := by
    by_contra hn
    exact ht v (by simp [D,kpMismatchIndicator,hva,hvb,hne,hn])
  have hsum := hs t
  rw [Finset.prod_eq_zero (Finset.mem_univ v) hv] at hsum
  have hti := (he i).mpr ⟨hu,hy,fun _ _ _ => ⟨.refl _⟩⟩
  let c := z * ∏ w ∈ Finset.univ.erase b, (C) w (t w) i
  have hc : c ≠ 0 := mul_ne_zero hz (Finset.prod_ne_zero_iff.mpr fun w _ => hti w)
  have eq (j : I) : z * (∏ w, (C) w (t w) j) = c * kpFibreTrace μ π hπ i b (B b y) j := by
    unfold kpFibreTrace
    split
    · next heq =>
      have hrest : (∏ w ∈ Finset.univ.erase b, (C) w (t w) j) =
          ∏ w ∈ Finset.univ.erase b, (C) w (t w) i := by
        refine Finset.prod_congr rfl fun w hw => ?_
        obtain ⟨f⟩ := heq w (Finset.mem_erase.mp hw).1
        exact DFunLike.congr_fun (Character.distribution_eq_of_equivariant (μ w) (π j w) (hπ j w) (π i w) (hπ i w)
          f.toLinearEquiv (fun x y => LinearMap.congr_fun (f.isIntertwining' x) y)) _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), hrest, htb, ← mul_assoc]
    · next hne =>
      rw [mul_zero]
      by_contra hj
      obtain ⟨hju,_,hjP⟩ := (he j).mp fun w =>
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hj) w (Finset.mem_univ w)
      apply hne
      intro w hwb
      by_cases hwa : w = a
      · subst w
        obtain ⟨f⟩ := ha j hju
        obtain ⟨g⟩ := ha i hu
        exact ⟨f.trans g.symm⟩
      exact hjP w hwa hwb
  refine ⟨hfin.subset ?_, ?_⟩
  · intro j hj w
    have hn := mul_ne_zero hc (Function.mem_support.mp hj)
    rw [← eq j] at hn
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) w (Finset.mem_univ w)
  · have hs' := hsum.mul_left c⁻¹
    rw [mul_zero] at hs'
    exact hs'.congr_fun fun j => by rw [eq j, inv_mul_cancel_left₀ hc]

end
local notation "M" => fun v i => Nonempty ((π i v).Equiv (ρ v))
variable [Fintype S]
  (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
  {a b w : S} {y : SchwartzBruhat (G b)} {t : SchwartzBruhat (G w)}
include hir hiρ

/-- A member matching both auxiliary types and differing at a free place
has zero total fibre trace at the second auxiliary test. -/
theorem HasKPTypeComparison.zeroFibre (h : HasKPTypeComparison μ π hπ ρ hρ a w t)
    (haw : w ≠ a) (i : I) (hia : (M) a i) (hiw : (M) w i)
    (hm : ∃ v, v ≠ a ∧ v ≠ w ∧ ¬ (M) v i) :
    HasKPZeroFibre μ π hπ i w t := by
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
  exact hfin.zeroFibre A B u x haw hir ρ hρ hiρ hr ha hz hs i hta htw hm

end Langlands.KazhdanPatterson

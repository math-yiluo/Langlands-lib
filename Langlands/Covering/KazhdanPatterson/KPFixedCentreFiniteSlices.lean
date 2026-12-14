import Langlands.Covering.KazhdanPatterson.KPFixedCentreRayTail

/-! # Extending ray comparisons one place at a time -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open scoped Classical

variable {I P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (tr : Option I → ℕ → ℂ) (A : Option I → Prop)

/-- With all other tests fixed, only finitely many local types at `v` can
contribute beyond a common threshold. The threshold and the types can depend
on the other tests. -/
def HasKPFiniteSlices : Prop :=
  ∀ (v : P) (f : ∀ w, SchwartzBruhat (G w)), ∃ S : Finset (Option I), ∀ᶠ k in atTop,
    ∀ i, A i → tr i k ≠ 0 →
      (∀ w, w ≠ v → Character.distribution (μ w) (π i w) (hπ i w) (f w) ≠ 0) →
      ∃ j ∈ S, Nonempty ((π i v).Equiv (π j v))

/-- The selected ray identity tested on prescribed local support sets. -/
def HasKPRestrictedRayComparison (T : ∀ v, Set (G v)) : Prop :=
  ∀ f : ∀ v, SchwartzBruhat (G v), (∀ v, Function.support (f v) ⊆ T v) →
    let t := fun i => if A i then ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) else 0
    ∀ᶠ k in atTop, HasSum (fun i => t (some i) * tr (some i) k) (t none * tr none k)

variable {μ π hπ tr A}

/-- Trace interpolation on finite families gives unrestricted comparisons
under finiteness of the individual slices, even when the index set is infinite. -/
theorem HasKPRestrictedRayComparison.extend {T : ∀ v, Set (G v)}
    (h : HasKPRestrictedRayComparison μ π hπ tr A T) (hs : HasKPFiniteSlices μ π hπ tr A)
    (ht : ∀ (v : P) (S : Finset (Option I)) (f : SchwartzBruhat (G v)),
      ∃ g : SchwartzBruhat (G v), Function.support g ⊆ T v ∧
        ∀ i ∈ S, Character.distribution (μ v) (π i v) (hπ i v) g =
          Character.distribution (μ v) (π i v) (hπ i v) f) :
    HasKPRayTailComparison tr A μ π hπ := by
  let d := fun i v => Character.distribution (μ v) (π i v) (hπ i v)
  let t := fun (f : ∀ v, SchwartzBruhat (G v)) i => if A i then ∏ v, d i v (f v) else 0
  have ext (s : Finset P) (f : ∀ v, SchwartzBruhat (G v))
      (hf : ∀ v ∉ s, Function.support (f v) ⊆ T v) :
      ∀ᶠ k in atTop, HasSum (fun i => t f (some i) * tr (some i) k) (t f none * tr none k) := by
    induction s using Finset.induction_on generalizing f with
    | empty => exact h f fun v => hf v (Finset.notMem_empty _)
    | @insert v s _ ih =>
      obtain ⟨S, hS⟩ := hs v f
      obtain ⟨g, hg, heg⟩ := ht v S (f v)
      let u := Function.update f v g
      have hu (w : P) (hw : w ≠ v) : u w = f w := Function.update_of_ne hw _ _
      have huv : u v = g := Function.update_self _ _ _
      have hs' (w : P) (hw : w ∉ s) : Function.support (u w) ⊆ T w := by
        by_cases he : w = v
        · subst w; rwa [huv]
        rw [hu w he]
        exact hf w (by simp [he, hw])
      filter_upwards [ih u hs', hS] with k hk hSk
      have heq (i : Option I) : t f i * tr i k = t u i * tr i k := by
        by_cases ha : A i
        · by_cases hk' : tr i k = 0
          · simp [hk']
          simp only [t, ite_eq_left ha]
          by_cases hne : ∀ w, w ≠ v → d i w (f w) ≠ 0
          · obtain ⟨j, hj, ⟨e⟩⟩ := hSk i ha hk' hne
            congr 1
            apply Finset.prod_congr rfl
            intro w _
            by_cases he : w = v
            · subst w
              rw [huv]
              unfold d
              rw [Character.distribution_eq_of_equivariant (μ v) (π i v) (hπ i v) (π j v)
                (hπ j v) e.toLinearEquiv (fun x z => LinearMap.congr_fun (e.isIntertwining' x) z)]
              exact (heg j hj).symm
            rw [hu w he]
          · push Not at hne
            obtain ⟨w, hw, hw0⟩ := hne
            have hw0' : d i w (u w) = 0 := by rwa [hu w hw]
            rw [Finset.prod_eq_zero (Finset.mem_univ w) hw0,
              Finset.prod_eq_zero (Finset.mem_univ w) hw0']
        · simp [t, ha]
      rw [heq none]
      exact hk.congr_fun fun i => heq (some i)
  exact fun f => ext Finset.univ f (by simp)

end Langlands.KazhdanPatterson

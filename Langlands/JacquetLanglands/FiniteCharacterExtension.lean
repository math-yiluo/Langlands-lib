import Langlands.JacquetLanglands.LocalCharacter
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff

/-! # Linear relations among finitely many characters on a dense open set

On a totally disconnected, locally compact, Hausdorff space, a distribution whose local value is
`0` at every point vanishes (`distribution_eq_zero_of_hasLocalValue_zero`).

For finitely many finite-dimensional smooth representations `τ i` of a locally profinite group
and coefficients `a i`, if `∑ a i Θ_{τ i}(f) = 0` for every test function `f` supported in a
dense open set `R`, then `∑ a i Θ_{τ i}(f) = 0` for every test function
(`sum_distribution_eq_zero_of_dense`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.JacquetLanglands

open HarmonicAnalysis MeasureTheory
open Langlands.Whittaker.BruhatCompatibleSupport (clopenCutoff clopenCutoff_apply_of_mem
  clopenCutoff_apply_of_notMem)

universe uX uG uV uι

section LocalValue

variable {X : Type uX} [TopologicalSpace X] [MeasurableSpace X] [T2Space X]
  [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

omit [MeasurableSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] in
/-- A test function is the sum of its cutoffs to a clopen set and to its complement. -/
theorem test_eq_clopenCutoff_add {V : Set X} (hV : IsClopen V) (f : SchwartzBruhat X) :
    f = clopenCutoff hV f + clopenCutoff hV.compl f := by
  apply Subtype.ext
  funext x
  change f x = clopenCutoff hV f x + clopenCutoff hV.compl f x
  by_cases hx : x ∈ V
  · rw [clopenCutoff_apply_of_mem hV f hx,
      clopenCutoff_apply_of_notMem hV.compl f (by simpa using hx), add_zero]
  · rw [clopenCutoff_apply_of_notMem hV f hx,
      clopenCutoff_apply_of_mem hV.compl f (by simpa using hx), zero_add]

/-- A distribution with local value `0` at every point is `0`. -/
theorem distribution_eq_zero_of_hasLocalValue_zero (μ : Measure X) (Φ : Distribution X)
    (h : ∀ x, HasLocalValue μ Φ x 0) : Φ = 0 := by
  classical
  choose U hU hxU hf using h
  have hW : ∀ x, ∃ W : Set X, IsCompact W ∧ IsClopen W ∧ x ∈ W ∧ W ⊆ U x :=
    fun x => exists_isCompact_isClopen_subset (hU x) (hxU x)
  choose W _ hWo hxW hWU using hW
  have key : ∀ s : Finset X, ∀ g : SchwartzBruhat X,
      Function.support (g : X → ℂ) ⊆ ⋃ x ∈ s, W x → Φ g = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      have hg0 : g = 0 := by
        apply Subtype.ext
        funext y
        by_contra hy
        have := hg hy
        simp at this
      rw [hg0, map_zero]
    | insert x s _ ih =>
      intro g hg
      rw [test_eq_clopenCutoff_add (hWo x) g, map_add]
      have h1 : Φ (clopenCutoff (hWo x) g) = 0 := by
        have hsupp : Function.support (clopenCutoff (hWo x) g : X → ℂ) ⊆ U x := by
          intro y hy
          rw [Function.mem_support] at hy
          apply hWU x
          by_contra hyW
          exact hy (clopenCutoff_apply_of_notMem (hWo x) g hyW)
        rw [hf x _ hsupp, zero_mul]
      have h2 : Φ (clopenCutoff (hWo x).compl g) = 0 := by
        apply ih
        intro y hy
        rw [Function.mem_support] at hy
        have hyW : y ∉ W x := by
          intro hyW
          exact hy (clopenCutoff_apply_of_notMem (hWo x).compl g (by simpa using hyW))
        have hyg : y ∈ Function.support (g : X → ℂ) := by
          rw [Function.mem_support]
          intro h0
          apply hy
          rw [clopenCutoff_apply_of_mem (hWo x).compl g (by simpa using hyW)]
          exact h0
        have := hg hyg
        simp only [Finset.set_biUnion_insert, Set.mem_union] at this
        exact this.resolve_left hyW
      rw [h1, h2, add_zero]
  ext f
  obtain ⟨s, hs⟩ := f.hasCompactSupport.isCompact.elim_finite_subcover (fun x => W x)
    (fun x => (hWo x).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hxW y⟩)
  rw [LinearMap.zero_apply]
  exact key s f fun y hy => hs (subset_tsupport _ hy)

end LocalValue

section Characters

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [mG : MeasurableSpace G] [BorelSpace G]

/-- Let `τ i` be finitely many finite-dimensional smooth representations of a locally profinite
group `G`, `a i` complex numbers, and `R` a dense open subset of `G`. If
`∑ a i Θ_{τ i}(f) = 0` for every test function `f` supported in `R` (for a Haar measure on the
Borel σ-algebra), then it holds for every test function. -/
theorem sum_distribution_eq_zero_of_dense {ι : Type uι} [Fintype ι] {V : ι → Type uV}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (τ : ∀ i, Representation ℂ G (V i)) (hτ : ∀ i, IsAdmissible (τ i)) (a : ι → ℂ)
    {R : Set G} (hRo : IsOpen R) (hRd : Dense R)
    (μ : Measure G) [μ.IsHaarMeasure]
    (h : ∀ f : SchwartzBruhat G, Function.support (f : G → ℂ) ⊆ R →
      ∑ i, a i * Character.distribution μ (τ i) (hτ i) f = 0) :
      ∀ f : SchwartzBruhat G, ∑ i, a i * Character.distribution μ (τ i) (hτ i) f = 0 := by
  have hm : mG = borel G := BorelSpace.measurable_eq
  subst mG
  let : MeasurableSpace G := borel G
  let Φ : Distribution G := ∑ i, a i • Character.distribution μ (τ i) (hτ i)
  have hΦ : ∀ f, Φ f = ∑ i, a i * Character.distribution μ (τ i) (hτ i) f := by
    intro f
    simp [Φ, LinearMap.sum_apply]
  let φ : G → ℂ := fun g => ∑ i, a i * LinearMap.trace ℂ (V i) (τ i g)
  have hloc : ∀ g, HasLocalValue μ Φ g (φ g) := by
    intro g
    have hi : ∀ i, HasLocalValue μ (Character.distribution μ (τ i) (hτ i)) g
        (LinearMap.trace ℂ (V i) (τ i g)) := fun i => hasCharacterValue_trace (τ i) (hτ i) g μ
    choose U hU hgU hf using hi
    refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, Set.mem_iInter.2 hgU, fun f hf' => ?_⟩
    rw [hΦ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf i f (hf'.trans (Set.iInter_subset _ i)), mul_assoc]
  have hR : ∀ g ∈ R, φ g = 0 := by
    intro g hg
    have h0 : HasLocalValue μ Φ g 0 := ⟨R, hRo, hg, fun f hf => by rw [hΦ, h f hf, zero_mul]⟩
    exact (hloc g).unique h0
  have hconst : ∀ g, ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ ∀ g' ∈ U, φ g' = φ g := by
    intro g
    obtain ⟨U, hU, hgU, hf⟩ := hloc g
    exact ⟨U, hU, hgU, fun g' hg' => (hloc g').unique ⟨U, hU, hg', hf⟩⟩
  have hzero : ∀ g, φ g = 0 := by
    intro g
    by_contra hg
    obtain ⟨U, hU, hgU, hφU⟩ := hconst g
    obtain ⟨g', hg'U, hg'R⟩ := hRd.inter_open_nonempty U hU ⟨g, hgU⟩
    exact hg ((hφU g' hg'U).symm.trans (hR g' hg'R))
  have hΦ0 : Φ = 0 := distribution_eq_zero_of_hasLocalValue_zero μ Φ fun g => by
    simpa [hzero g] using hloc g
  intro f
  rw [← hΦ, hΦ0, LinearMap.zero_apply]

end Characters

end Langlands.JacquetLanglands

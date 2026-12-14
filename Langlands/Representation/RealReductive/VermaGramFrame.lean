import Langlands.Representation.RealReductive.VermaGramOperators

/-! # Signatures from spanning words -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Module Filter
open scoped ComplexConjugate _root_.Topology

variable {X I T J : Type*} [TopologicalSpace X] {V : X → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
    (B : ∀ t, V t →ₗ[ℂ] V t →ₗ⋆[ℂ] ℂ) (v : T → ∀ t, V t)

/-- The submodule of sections formed with constant coefficients. -/
def sectionSpan : Submodule ℂ (∀ t, V t) := Submodule.span ℂ (Set.range v)

omit [TopologicalSpace X] in
theorem sectionSpan_surjective (hs : ∀ t, Submodule.span ℂ (Set.range fun i => v i t) = ⊤)
    (t : X) (x : V t) : ∃ s ∈ sectionSpan v, s t = x := by
  have hx : x ∈ Submodule.span ℂ (Set.range fun i => v i t) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨v i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, rfl⟩ := hz
    exact ⟨a + b, add_mem ha hb, rfl⟩
  | smul a y _ hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a • b, Submodule.smul_mem _ _ hb, rfl⟩

theorem sectionSpan_continuous (hc : ∀ i j, Continuous fun t => B t (v i t) (v j t))
    (s : ∀ t, V t) (hs : s ∈ sectionSpan v) (u : ∀ t, V t) (hu : u ∈ sectionSpan v) :
    Continuous fun t => B t (s t) (u t) := by
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    induction hu using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact hc i j
    | zero => simp [continuous_const]
    | add z a _ _ hz ha => simp only [Pi.add_apply, map_add]; exact hz.add ha
    | smul a z _ hz =>
      simp only [Pi.smul_apply, map_smulₛₗ, smul_eq_mul]
      exact (continuous_const (y := conj a)).mul hz
  | zero => simp [continuous_const]
  | add y z _ _ hy hz => simp only [Pi.add_apply, map_add, LinearMap.add_apply]; exact hy.add hz
  | smul a y _ hy =>
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (continuous_const (y := a)).mul hy

variable [Fintype J] (l : Filter X) (ε : I → ℤ) (w : T → List I) (r : J → T) (e : J → ℤ)

/-- The word sections span each fiber. A selection of words, of size the dimension,
has distinct multisets and specified product signs. -/
structure WordFrame : Prop where
  span : ∀ t, Submodule.span ℂ (Set.range fun i => v i t) = ⊤
  limit : ∀ i j, SignedLimit l (((w j).map ε).prod : ℤ) ((w i : Multiset I) = ↑(w j))
    (fun t => B t (v i t) (v j t))
  dim : ∀ t, finrank ℂ (V t) = Fintype.card J
  distinct : Function.Injective fun j => (w (r j) : Multiset I)
  signs : ∀ j, (e j = 1 ∨ e j = -1) ∧ ((w (r j)).map ε).prod = e j

variable {B v l ε w r e} (h : WordFrame B v l ε w r e)
include h

theorem WordFrame.eventually : ∀ᶠ t in l, HasInertia (B t) (∑ j, e j) := by
  have hl := fun i j => (h.limit (r i) (r j)).2
  choose a ha hp hz using hl
  refine eventually_inertia_diagonal B (fun t j => v (r j) t) l
    (fun i j => (a i j : ℂ)) e ⟨fun j => (h.signs j).1, ?_, ?_⟩ ha h.dim
  · intro j
    simpa only [Complex.ofReal_re, (h.signs j).2] using hp j j rfl
  · intro i j hij
    simp only [hz i j (fun he => hij (h.distinct he)), Complex.ofReal_zero]

theorem WordFrame.inertia [l.NeBot] [PreconnectedSpace X] [∀ t, FiniteDimensional ℂ (V t)]
    (hh : ∀ t x y, conj (B t x y) = B t y x)
    (hn : ∀ t x, (∀ y, B t x y = 0) → x = 0)
    (t : X) : HasInertia (B t) (∑ j, e j) :=
  inertia_constant B (sectionSpan v) (sectionSpan_surjective v h.span)
    (sectionSpan_continuous B v (fun i j => (h.limit i j).1))
    (fun a b => (h.dim a).trans (h.dim b).symm) hh hn _ h.eventually.exists t

end Langlands.RealReductive.Zuckerman

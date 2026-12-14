import Langlands.Representation.RealReductive.VermaGramRecursion

/-! # Gram recursion for families of adjoint operators -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Filter
open scoped ComplexConjugate _root_.Topology

variable {I W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Ordered product, with the rightmost operator acting first. -/
def wordOp (E : I → Module.End ℂ W) (w : List I) : Module.End ℂ W := (w.map E).prod

@[simp] theorem wordOp_nil (E : I → Module.End ℂ W) (y : W) : wordOp E [] y = y := rfl

@[simp] theorem wordOp_cons (E : I → Module.End ℂ W) (i : I) (v : List I) (y : W) :
    wordOp E (i :: v) y = E i (wordOp E v y) := rfl

theorem wordOp_append (E : I → Module.End ℂ W) (p v : List I) (y : W) :
    wordOp E (p ++ v) y = wordOp E p (wordOp E v y) := by
  simp only [wordOp, List.map_append, List.prod_append, Module.End.mul_apply]

variable {X : Type*} [TopologicalSpace X] {V : X → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
    (l : Filter X) (ε : I → ℤ) (B : ∀ t, V t →ₗ[ℂ] V t →ₗ⋆[ℂ] ℂ)
    (x : ∀ t, V t) (E F : ∀ t, I → Module.End ℂ (V t))

/-- Operator hypotheses for a normalized cyclic vector and adjoint pairs.
The diagonal commutator is only required to act by a scalar on words. -/
structure GramOperators : Prop where
  hermitian : ∀ t y z, conj (B t y z) = B t z y
  unit : ∀ t, B t (x t) (x t) = 1
  adjoint : ∀ t i y z, B t (E t i y) z = B t y (F t i z)
  kill : ∀ t i, F t i (x t) = 0
  same : ∀ i v, ∃ c : X → ℂ, SignedLimit l (ε i) True c ∧
    ∀ t, ⁅F t i, E t i⁆ (wordOp (E t) v (x t)) = c t • wordOp (E t) v (x t)
  other : ∀ i j, i ≠ j → ∃ (c : X → ℂ) (k : I), Continuous c ∧ Tendsto c l (𝓝 0) ∧
    ((∀ t, ⁅F t i, E t j⁆ = c t • E t k) ∨ (∀ t, ⁅F t i, E t j⁆ = c t • F t k))

namespace GramOperators

def gram (v u : List I) (t : X) : ℂ :=
  B t (wordOp (E t) v (x t)) (wordOp (E t) u (x t))

def inserted (p : List I) (i : I) (v u : List I) (t : X) : ℂ :=
  B t (wordOp (E t) p (F t i (wordOp (E t) v (x t)))) (wordOp (E t) u (x t))

private theorem commute (f g : Module.End ℂ W) (y : W) :
    f (g y) = g (f y) + ⁅f, g⁆ y := by
  change f (g y) = g (f y) + (f (g y) - g (f y))
  abel

variable {l ε B x E F} (h : GramOperators l ε B x E F)
include h

theorem recursion : GramRecursion l ε (gram B x E) (inserted B x E F) where
  unit := funext h.unit
  vacuum i v := by
    funext t
    simp [gram, h.adjoint, h.kill]
  adjoint i v u := by
    funext t
    simp only [gram, inserted, wordOp_nil, wordOp_cons]
    rw [← h.hermitian, h.adjoint, h.hermitian]
  kill p i u := by
    funext t
    simp [inserted, h.kill]
  same p i v u := by
    obtain ⟨c, hc, he⟩ := h.same i v
    refine ⟨c, hc, funext fun t => ?_⟩
    simp only [inserted, gram, wordOp_append, wordOp_cons, wordOp_nil]
    rw [commute (F t i), he, map_add, map_smul, map_add, map_smul]; rfl
  other p i j v u hij := by
    obtain ⟨c, k, hc, hl, he⟩ := h.other i j hij
    refine ⟨c, k, hc, hl, ?_⟩
    rcases he with he | he
    · left
      funext t
      simp only [inserted, gram, wordOp_append, wordOp_cons, wordOp_nil]
      rw [commute (F t i), he, LinearMap.smul_apply, map_add, map_smul, map_add, map_smul]; rfl
    · right
      funext t
      simp only [inserted, wordOp_append, wordOp_cons, wordOp_nil]
      rw [commute (F t i), he, LinearMap.smul_apply, map_add, map_smul, map_add, map_smul]; rfl

theorem entry (v u : List I) :
    SignedLimit l (((u.map ε).prod : ℤ) : ℝ) ((v : Multiset I) = ↑u)
      (fun t => B t (wordOp (E t) v (x t)) (wordOp (E t) u (x t))) :=
  h.recursion.entry v u

end GramOperators
end Langlands.RealReductive.Zuckerman

import Langlands.Stabilization.Local.WeightedCharacters.LeviCoefficient
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The adjoint weight space and its endoscopic summands -/

noncomputable section
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped Matrix.Norms.Operator

universe u

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- Tangents at the identity, in the given complex matrix realization. -/
def matrixLie (G : Subgroup (ComplexGL n)) : Submodule ℂ (Mat n) where
  carrier := {X | ∃ c : ℂ → ComplexGL n, (∀ t, c t ∈ G) ∧ c 0 = 1 ∧
    HasDerivAt (fun t => (c t).val) X 0}
  zero_mem' := ⟨fun _ => 1, fun _ => G.one_mem, rfl, hasDerivAt_const _ _⟩
  add_mem' := by
    rintro X Y ⟨c, hc, hc0, dc⟩ ⟨d, hd, hd0, dd⟩
    refine ⟨fun t => c t * d t, fun t => G.mul_mem (hc t) (hd t), by simp [hc0, hd0], ?_⟩
    have h := dc.mul dd
    simp only [hc0, hd0, Units.val_one, mul_one, one_mul] at h
    exact h
  smul_mem' := by
    rintro a X ⟨c, hc, hc0, dc⟩
    refine ⟨fun t => c (a * t), fun t => hc _, by simp [hc0], ?_⟩
    exact dc.scomp_of_eq 0 (hasDerivAt_const_mul a) (by simp)

/-- Matrix conjugation on the ambient vector space. -/
def matrixAd (s : ComplexGL n) : Module.End ℂ (Mat n) :=
  LinearMap.mulLeft ℂ s.val * LinearMap.mulRight ℂ (s⁻¹).val

/-- The simultaneous `α`-weight space in the Lie algebra of the ambient dual group. -/
def adjointWeight (G Z : Subgroup (ComplexGL n)) (α : Z →* ℂˣ) : Submodule ℂ (Mat n) :=
  matrixLie G ⊓ ⨅ z : Z, (matrixAd z.val).eigenspace (α z : ℂ)

/-- The `α(z)⁻¹`-eigenspace of `s` inside the weight space, indexed by `z` modulo `ker α`. -/
def adjointPiece (G Z : Subgroup (ComplexGL n)) (α : Z →* ℂˣ) (s : ComplexGL n)
    (q : Z ⧸ α.ker) : Submodule ℂ (Mat n) :=
  adjointWeight G Z α ⊓ (matrixAd s).eigenspace ((QuotientGroup.kerLift α q)⁻¹ : ℂˣ).val

/-- Mœglin–Waldspurger X.4.1, equation (1) and its reindexing on p. 1177.
The summands cut out by the translated endoscopic elements are independent,
span, have finite support, and are preserved by compatible parameter elements. -/
def AdjointWeightDecompositionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {R : TwistedMatrixLGroup W} {b : W → ComplexGL R.n}
    (E : EndoscopicDatum R b) (G : Subgroup (ComplexGL R.n)),
    R.dual ≤ G → R.twist ∈ Subgroup.normalizer (G : Set _) →
    ∀ (α : twistFixed R →* ℂˣ), Function.Surjective α →
    let V := adjointWeight G (twistFixed R) α
    let P := adjointPiece G (twistFixed R) α E.s
    (∀ z : twistFixed R, P (QuotientGroup.mk z) = V ⊓ (matrixAd (E.s * z.val)).eigenspace 1) ∧
    iSupIndep P ∧ (⨆ q, P q) = V ∧ Finite {q // P q ≠ ⊥} ∧
    (∀ x ∈ R.group, x.1 ∈ Subgroup.normalizer (G : Set _) → ∀ X ∈ V, matrixAd x.1 X ∈ V) ∧
    (∀ x ∈ E.group, x.1 ∈ Subgroup.normalizer (G : Set _) → E.cocycle x.2 ∈ Subgroup.centralizer (G : Set _) →
      ∀ q, ∀ X ∈ P q, matrixAd x.1 X ∈ P q)

end Langlands.Stabilization.Local.WeightedCharacters

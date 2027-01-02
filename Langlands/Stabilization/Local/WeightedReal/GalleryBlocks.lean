import Langlands.Stabilization.Local.WeightedReal.CompactContinuation

/-! # Chamber operators from regular wall maps -/

noncomputable section

open Set Langlands Langlands.Archimedean Langlands.RealReductive Langlands.GMFamily
open Langlands.Analysis.IsotypicBlockTrace
open Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

/-- Propagate analytic unitary operators from one chamber via the rank-one
wall formulas on a dense set. Use fixed compact-equivariant identifications
to express every output in the same compact block. -/
def GalleryBlocksStatement : Prop :=
  ∀ {K : Type u} [Group K] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (τ : Representation ℂ K V),
    let F := (FiniteVectors.subrepresentation τ).toSubmodule
    let ρ := FiniteVectors.representation τ
    ∀ [IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule],
    let I := KFiniteDual.Block ρ
    let p := fun i : I => KFiniteDual.proj i
    ∀ hp : IsBlockFamily ρ p,
    letI := hp.fin
    ∀ ℓ : ∀ i, V →L[ℂ] (p i).range, (∀ i (v : F), (ℓ i v).val = p i v) →
    ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ →
    ∀ {Y : Finset E → Type z} [∀ S, NormedAddCommGroup (Y S)] [∀ S, InnerProductSpace ℂ (Y S)]
      (π : ∀ S, Representation ℂ K (Y S)) (L : ∀ S, V ≃ₗᵢ[ℂ] Y S),
      (∀ S ∈ parabolics Φ a, ∀ k u, L S (τ k u) = π S k (L S u)) →
    ∀ (D : Set (StrongDual ℝ a)) (T : ∀ S, StrongDual ℝ a → V → Y S), Dense D →
      (∃ P ∈ parabolics Φ a, ∀ x ∈ D, ∀ u, T P x u = L P u) →
      (∀ S ∈ parabolics Φ a, ∀ R ∈ parabolics Φ a, ∀ v : a, IsAdjacentAlong Φ a S R v →
        ∃ A : ℝ → Y R ≃ₗᵢ[ℂ] Y S,
          (∀ s k u, A s (π R k u) = π S k (A s u)) ∧
          (∀ u : (FiniteVectors.subrepresentation (π R)).toSubmodule,
            AnalyticOnNhd ℝ (fun s => A s u) univ) ∧
          ∀ x ∈ D, ∀ u, T S x u = A (x v) (T R x u)) →
      ∃ N : ∀ i, Finset E → StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] (p i).range,
        ∀ i, RankOneTransitions (H := ↥(p i).range) (K := fun _ => ↥(p i).range) Φ a (N i) ∧
          (∀ S ∈ parabolics Φ a, ∀ u, AnalyticOnNhd ℝ (fun x => N i S x u) univ) ∧
          ∀ S ∈ parabolics Φ a, ∀ x ∈ D, ∀ u : (p i).range,
            L S (N i S x u).val.val = T S x u.val.val

end Langlands.Stabilization.Local.WeightedReal

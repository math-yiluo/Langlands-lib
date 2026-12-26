import Langlands.Stabilization.Local.WeightedReal.CompactContinuation
import Langlands.Stabilization.Local.WeightedReal.ContinuedTrace

/-! # Regular chamber values determine the shifts at all unitary parameters -/

noncomputable section

open Set Langlands Langlands.Archimedean Langlands.RealReductive Langlands.GMFamily
open Langlands.Analysis.IsotypicBlockTrace Langlands.Analysis.Meromorphic
open Langlands.Analysis.SeveralComplex Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z q

/-- Weak meromorphic orbits in fixed target models, with real root poles on
finite vectors and generic unitary compatibilities, determine strongly
continuous chamber maps and meromorphic shifts even at singular parameters. -/
def ChamberShiftsStatement : Prop :=
  ∀ {K : Type u} [Group K] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (τ : Representation ℂ K V),
    let F := (FiniteVectors.subrepresentation τ).toSubmodule
    let ρ := FiniteVectors.representation τ
    Dense (F : Set V) → ∀ [IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule],
    let I := KFiniteDual.Block ρ
    let p := fun i : I => KFiniteDual.proj i
    IsBlockFamily ρ p → ∀ ℓ : ∀ i, V →L[ℂ] (p i).range,
      (∀ i (v : F), (ℓ i v).val = p i v) →
    ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (Φ : Finset E) (a : Submodule ℝ E) {n : ℕ} (e : StrongDual ℝ a ≃L[ℝ] (Fin n → ℝ))
      {ι : Type z} (l : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∀ k (x : Fin n → ℝ), (l k (fun j => (x j : ℂ))).im = 0) →
      (∀ k, ∃ x : Fin n → ℝ, l k (fun j => (x j : ℂ)) ≠ 0) →
    ∀ Δ : Set (Set (Fin n → ℂ)), LocallyFiniteDivisors Δ →
      let D := (⋃₀ Δ)ᶜ
      IsOpen D → Dense D →
    ∀ (T : Finset E → StrongDual ℝ a → V ≃ₗᵢ[ℂ] V) (A : Set V)
      {Y : Finset E → Type q} [∀ S, AddCommGroup (Y S)] [∀ S, Module ℂ (Y S)]
      [∀ S, TopologicalSpace (Y S)] (G : V → ∀ S, (Fin n → ℂ) → Y S)
      (L : ∀ S, Y S →L[ℂ] V),
      let j := realSlice 0 ∘ e
      let U := j ⁻¹' D
      (∀ S ∈ parabolics Φ a, ∀ x ∈ U, ∀ k v, T S x (τ k v) = τ k (T S x v)) →
      TransitionsOn (K := fun _ => V) Φ a T U →
      (∀ S ∈ parabolics Φ a, ∀ v ∈ A ∪ (F : Set V),
        IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (G v S) D ∧
        ∀ x ∈ U, L S (G v S (j x)) = T S x v) →
      (∀ S ∈ parabolics Φ a, ∀ v : F, ∀ m : StrongDual ℂ V,
        HasRootHyperplanePoles l univ (fun z => m (L S (G v S z))) D) →
      ∃ (N : ∀ i, Finset E → StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] (p i).range)
        (W : Finset E → StrongDual ℝ a → V ≃ₗᵢ[ℂ] V),
        (∀ i, RankOneTransitions (H := ↥(p i).range) (K := fun _ => ↥(p i).range) Φ a (N i)) ∧
        (∀ S ∈ parabolics Φ a, EqOn (W S) (T S) U ∧
          (∀ v, Continuous (fun x => W S x v) ∧ Continuous (fun x => (W S x).symm v)) ∧
          (∀ v : F, AnalyticOnNhd ℝ (fun x => W S x v) univ) ∧
          ∀ i, (∀ v, AnalyticOnNhd ℝ (fun x => N i S x v) univ) ∧
            (∀ x v, ℓ i (W S x v) = N i S x (ℓ i v))) ∧
        ∀ x, let P := fun S => (W S x).symm.toLinearIsometry.toContinuousLinearMap.comp (L S)
             ∀ v ∈ A, IsMeromorphicShift (I := I) (H := fun i => ↥(p i).range)
               (K := fun i _ => ↥(p i).range) Φ a ℓ N x v e
               (ContinuousLinearEquiv.refl ℂ _) (j x) (G v) P (fun _ => Δ)

end Langlands.Stabilization.Local.WeightedReal

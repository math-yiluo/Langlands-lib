import Langlands.Stabilization.Ordinary.Local.MixedGermPassage
import Langlands.Stabilization.Ordinary.Local.ShalikaCoordinates

/-! # Interpolation of compound forms on finite-dimensional orbital germ spaces -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Ordinary.Local

/-- View the projection of a regular orbital evaluation in a given space
of distributions containing the local germ dual. -/
def projectedRow {A : Tests.{u,v}} {N : Filter A.Index} {S : Submodule ℂ (Dist A)}
    (h : geometricAt A N ≤ S) {g : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A N g)
    (i : A.Index) : S := ⟨g (A.eval i), h (hg.1 ⟨_, rfl⟩)⟩

/-- A single finite system of geometric inputs and split tests recovers
every multilinear form on the product of fibres and on nearby projected
rows. Consequently the diagonal identity is equivalent to representability
by a finite split expression. -/
def CompoundShalikaStatement : Prop :=
  ∀ (W : Type w) [Fintype W] (A : W → Tests.{u,v}) (N : ∀ w, Filter (A w).Index)
    [∀ w, FiniteDimensional ℂ (geometricAt (A w) (N w))]
    (S : ∀ w, Submodule ℂ (Dist (A w))) (hs : ∀ w, geometricAt (A w) (N w) ≤ S w)
    (g : ∀ w, Dist (A w) →ₗ[ℂ] Dist (A w)) (hg : ∀ w, IsGerm (A w) (N w) (g w)),
    let D := fun w => ↥(S w)
    let n := ∏ w, Module.finrank ℂ (geometricAt (A w) (N w))
    let p := fun i : ∀ w, (A w).Index => fun w => projectedRow (hs w) (hg w) (i w)
    (∃ (b : Fin n → ∀ w, D w) (f : Fin n → ∀ w, (A w).Q),
      let P := fun H : MultilinearMap ℂ D ℂ => compoundEvaluation (A := A) (fun k => H (b k)) f
      (∀ k w, (b k w).val ∈ geometricAt (A w) (N w)) ∧
      (∀ δ : ∀ w, D w, (∀ w, (δ w).val ∈ geometricAt (A w) (N w)) →
        ∀ H : MultilinearMap ℂ D ℂ, H δ = P H (fun w => (δ w).val)) ∧
      (∀ᶠ i in Filter.pi N, ∀ H : MultilinearMap ℂ D ℂ,
        H (p i) = P H (fun w => (A w).eval (i w)))) ∧
    ∀ (H : MultilinearMap ℂ D ℂ) (r : (∀ w, (A w).Index) → ℂ),
      splitGermValues (A := A) (fun w => (S w).subtype) N r H ↔
        ∀ᶠ i in Filter.pi N, r i = H (p i)

end Langlands.Stabilization.Ordinary.Local

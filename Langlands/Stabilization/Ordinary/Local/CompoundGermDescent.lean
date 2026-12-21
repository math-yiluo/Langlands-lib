import Langlands.Endoscopy.Weighted.OrbitalGerm
import Mathlib.Order.Filter.Pi

/-! # Simultaneous singular comparison at a finite set of places -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

/-- Evaluate a finite sum of products of local test representatives. -/
def compoundEvaluation {V : Type w} [Fintype V] {A : V → Tests.{u,v}}
    {K : Type z} [Fintype K] (d : K → ℂ) (f : ∀ _ : K, ∀ v, (A v).Q)
    (δ : ∀ v, Dist (A v)) : ℂ :=
  ∑ k, d k * ∏ v, δ v (f k v)

/-- A finite sum of split local representatives vanishes on a product
of detecting loci as a germ exactly when it vanishes on all tuples of
local distributions. In that case the vanishing holds on a full product
neighborhood. No dimension bound on the local quotients is required. -/
def CompoundGermDescentStatement : Prop :=
  ∀ (V : Type w) [Fintype V] (A : V → Tests.{u,v})
    (L : ∀ v, Filter (A v).Index) (R : ∀ v, Set (A v).Index),
    (∀ v, Detects (A v) (L v) (R v)) →
    ∀ (K : Type z) [Fintype K] (d : K → ℂ) (f : ∀ _ : K, ∀ v, (A v).Q),
    let P := compoundEvaluation (A := A) d f
    let regular := fun i : ∀ v, (A v).Index => P (fun v => (A v).eval (i v))
    let singular := ∀ δ : ∀ v, Dist (A v), (∀ v, δ v ∈ geometricAt (A v) (L v)) → P δ = 0
    ((∀ᶠ i in Filter.pi L, (∀ v, i v ∈ R v) → regular i = 0) ↔ singular) ∧
    (singular → ∀ᶠ i in Filter.pi L, regular i = 0)

end Langlands.Stabilization.Ordinary.Local

import Langlands.Stabilization.StandardModel.SigmaData

/-! # Continuous homomorphic lifts of an outer action on a reductive matrix group -/

namespace Langlands.Stabilization.Elliptic

open Endoscopy.Parameter

set_option autoImplicit false

/-- Let `H` be a Zariski-closed subgroup of `GL_n(ℂ)`, connected in the classical topology,
with no nontrivial normal subgroup consisting of unipotent elements. Let `E` be a subgroup of
`GL_n(ℂ) × W`, for a topological group `W`, whose fibre over `1` is `H` and which maps onto
`W`, and suppose that the elements of `E` over some open subgroup of `W` act on `H` by inner
automorphisms of `H`. Then there is a continuous homomorphism `c : W → GL_n(ℂ)` whose values
normalize `H` such that every `x ∈ E` acts on `H` as conjugation by `c x.2` times an element
of `H`. -/
def OuterActionLiftStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] {n : ℕ}
    (H : Subgroup (ComplexGL n)) (E : Subgroup (ComplexGL n × W)),
    StandardModel.Algebraic H → IsConnected (H : Set (ComplexGL n)) →
    (∀ N : Subgroup H, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
    (∀ g : ComplexGL n, (g, (1 : W)) ∈ E ↔ g ∈ H) →
    (∀ w : W, ∃ g : ComplexGL n, (g, w) ∈ E) →
    (∃ U : Subgroup W, IsOpen (U : Set W) ∧
      ∀ x ∈ E, x.2 ∈ U → ∃ h ∈ H, ∀ y ∈ H, x.1 * y * x.1⁻¹ = h * y * h⁻¹) →
    ∃ c : W →* ComplexGL n, Continuous c ∧
      (∀ w : W, ∀ y ∈ H, c w * y * (c w)⁻¹ ∈ H) ∧
      ∀ x ∈ E, ∃ h ∈ H, ∀ y ∈ H, x.1 * y * x.1⁻¹ = (c x.2 * h) * y * (c x.2 * h)⁻¹

end Langlands.Stabilization.Elliptic

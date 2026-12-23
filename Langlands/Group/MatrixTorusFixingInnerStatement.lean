import Langlands.Group.AlgebraicMatrixPowers
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Constructions

/-! # Automorphisms of a complex matrix group fixing a maximal torus are inner -/

namespace Langlands.Group

open Matrix
open Langlands.Group.AlgebraicMatrixPowers

set_option autoImplicit false

/-- Let `G` be a polynomially defined (Zariski closed) connected subgroup of `GL_n(ℂ)` with no
nontrivial normal subgroup consisting of unipotent matrices, and let `S ≤ G` be a connected
subgroup which is simultaneously diagonalizable and equal to its own centralizer in `G`, so that
`S` is a maximal torus of the connected reductive group `G`. If `g ∈ GL_n(ℂ)` normalizes `G` and
commutes with every element of `S`, then conjugation by `g` agrees on `G` with conjugation by an
element of `S` (Conrad, *Reductive group schemes*, Corollary 1.5.3). -/
def MatrixTorusFixingInnerStatement : Prop :=
  ∀ (n : ℕ) (G S : Subgroup (GL (Fin n) ℂ)),
    IsPolynomiallyDefined G → IsConnected (G : Set (GL (Fin n) ℂ)) →
    (∀ N : Subgroup G, N.Normal →
      (∀ y ∈ N, IsNilpotent ((y : GL (Fin n) ℂ).val - 1)) → N = ⊥) →
    S ≤ G → IsConnected (S : Set (GL (Fin n) ℂ)) →
    (∃ p : GL (Fin n) ℂ, ∀ s ∈ S, ∃ d : Fin n → ℂ,
      ((p * s * p⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d) →
    G ⊓ Subgroup.centralizer (S : Set (GL (Fin n) ℂ)) = S →
    ∀ g : GL (Fin n) ℂ, (∀ y : GL (Fin n) ℂ, g * y * g⁻¹ ∈ G ↔ y ∈ G) →
      (∀ s ∈ S, g * s = s * g) →
      ∃ t ∈ S, ∀ y ∈ G, g * y * g⁻¹ = t * y * t⁻¹

end Langlands.Group

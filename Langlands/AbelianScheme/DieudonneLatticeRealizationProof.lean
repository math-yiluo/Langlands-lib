import Langlands.AbelianScheme.DieudonneLatticeRealizationStatement
import Langlands.AbelianScheme.DieudonneLatticeTransfer
import Langlands.AbelianScheme.PDivisibleIsogenyRealization

/-! # Realizing a stable Dieudonné lattice by a rational abelian isomorphism -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
namespace Langlands.AbelianScheme

theorem dieudonneLatticeRealization :
    DieudonneLatticeRealizationStatement.{u} := by
  intro p hp k hk hchar hperf D A N hN hF hV
  obtain ⟨t⟩ := LatticeIsogeny.exists_of_stable D (A.pDivisibleGroup p) N hF hV
  obtain ⟨B, e, τ, h⟩ := t.realize pDivisibleIsogenyRealization
  refine ⟨B, e, ?_⟩
  rw [funext h]
  exact (Function.Surjective.range_comp (LatticeIsogeny.surjective_of_iso D τ)
    (g := t.model.embed)).trans t.image

end Langlands.AbelianScheme

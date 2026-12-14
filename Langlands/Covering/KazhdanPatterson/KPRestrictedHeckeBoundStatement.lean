import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence Filter
open scoped InnerProductSpace RestrictedProduct

/-- The level subgroup of a restricted product, imposing the distinguished
subgroup at every coordinate. -/
def kpProductLevel {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i)) :
    Subgroup (Πʳ i, [G i, K i]) where
  carrier := {x | ∀ i, x i ∈ K i}
  one_mem' := fun i => (K i).one_mem
  mul_mem' hx hy i := (K i).mul_mem (hx i) (hy i)
  inv_mem' hx i := (K i).inv_mem (hx i)

/-- Local finite dimensionality and scalar action almost everywhere imply
finite dimensionality of the algebra acting on the global fixed space. -/
def KPRestrictedHeckeBoundStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (G : ι → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : (Πʳ i, [G i, K i]) →* (E →L[ℂ] E)), (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    let A := fun i => heckeAlgebra (π.comp (RestrictedProduct.mulSingleMonoidHom K i)) (K i)
    (∀ i, FiniteDimensional ℂ (A i)) →
    (∀ᶠ i in cofinite, ∀ a ∈ A i, ∃ c : ℂ, a = c • 1) →
    FiniteDimensional ℂ (heckeAlgebra π (kpProductLevel K))

end Langlands.KazhdanPatterson

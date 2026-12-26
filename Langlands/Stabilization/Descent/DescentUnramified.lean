import Langlands.Stabilization.Descent.DescentGeneration
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Units

/-! # The adjoint level and triviality on the integral product in VII.7.4 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Filter RestrictedProduct DescentGeneration
open scoped Classical

universe u v

/-- Transport to unramified points at one place. The row `cosets` says
that each integral coset modulo the connected level has a representative
from the subgroup killed by the adjoint map. -/
structure AdjointLevel {I : Type v} [Group I] (K : Subgroup I) where
  U : Type v
  A : Type v
  B : Type v
  [groupU : Group U]
  [groupA : Group A]
  [groupB : Group B]
  j : I →* U
  p : I →* A
  q : U →* B
  r : A →* B
  square : ∀ x, r (p x) = q (j x)
  level : Subgroup U
  connected : Subgroup U
  Z : Subgroup U
  adj : Subgroup A
  adjNr : Subgroup B
  integral : K ≤ level.comap j
  cosets : ∀ a ∈ level, ∃ z ∈ Z, a * z⁻¹ ∈ level ⊓ connected
  central : Z ≤ q.ker
  image : level ⊓ connected ≤ adjNr.comap q
  intersection : adj = adjNr.comap r
  χ : A →* ℂˣ
  unramified : adj ≤ χ.ker

attribute [instance] AdjointLevel.groupU AdjointLevel.groupA AdjointLevel.groupB

/-- The local adjoint inclusion (4) and its consequence for the two
characters on the full product of integral groups away from `V`. -/
def DescentUnramifiedStatement : Prop :=
  ∀ {ι : Type u} {I : ι → Type v} [∀ i, Group (I i)] [∀ i, TopologicalSpace (I i)]
    (K : ∀ i, Subgroup (I i)) (V : Finset ι)
    (L : ∀ i, i ∉ V → AdjointLevel (K i)) (ω ωH : Adeles K →* ℂˣ),
    Continuous ω → Continuous ωH →
    (∀ i, i ∉ V → ∀ a ∈ K i, ω (mulSingle K i a) = 1) →
    (∀ i (h : i ∉ V) a, ωH (mulSingle K i a) = (L i h).χ ((L i h).p a)) →
    (∀ i (h : i ∉ V), (K i).map (L i h).p ≤ (L i h).adj ∧
      ∀ a ∈ K i, ωH (mulSingle K i a) = 1) ∧
    integral K ↑V ≤ ω.ker ⊓ ωH.ker

end Langlands.Stabilization.Descent

import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence
open scoped InnerProductSpace

/-- The algebra of operators on the Hilbert fixed space has dimension at most
the square of the dimension of the smooth fixed space, independently of
multiplicity. At a spherical line every compressed translation is scalar. -/
def KPIsotypicHeckeBoundStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* (E →L[ℂ] E)), (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G W), IsAdmissible τ →
    let Hom : Set (W →ₗ[ℂ] E) := {T | ∀ g x, T (τ g x) = π g (T x)}
    (⨆ T ∈ Hom, LinearMap.range T).topologicalClosure = ⊤ →
    ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
    let d := Module.finrank ℂ (fixedVectors τ K.toSubgroup)
    let A := heckeAlgebra π K.toSubgroup
    FiniteDimensional ℂ A ∧ Module.finrank ℂ A ≤ d ^ 2 ∧
      (d ≤ 1 → ∀ a ∈ A, ∃ c : ℂ, a = c • 1)

end Langlands.KazhdanPatterson

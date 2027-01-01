import Langlands.Representation.Aubert.Twisted.Extension
import Langlands.Representation.Plancherel.UnramifiedCharacterTransport

/-! # Unramified twists across the two components -/

namespace Langlands.Endoscopy.CoTempered
open Aubert.Twisted Plancherel
open scoped NNReal
universe u i

/-- Extend invariant norms across an outside involution. This identifies the
unramified character spaces with their compact-open topologies. -/
def InitialComponentNormsStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} (D : IndexTwo H), IsOpen (H : Set G) →
    ∀ {J : Type i} (ν : J → (H →* ℝ≥0ˣ)), (∀ j, Continuous (ν j)) →
    (∀ j x, ν j (D.conjugation x) = ν j x) →
    ∃ μ : J → (G →* ℝ≥0ˣ), (∀ j, Continuous (μ j)) ∧ (∀ j, μ j D.ε = 1) ∧
      (∀ j (x : H), μ j x = ν j x) ∧
      ∃ t : unramifiedCharacters ν ≃ₜ* unramifiedCharacters μ,
        (∀ χ, (t χ).val D.ε = 1) ∧ (∀ χ (x : H), (t χ).val x = χ.val x)

end Langlands.Endoscopy.CoTempered

import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Infinitesimal-character fibres for compact real reductive groups -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- For a compact real reductive group, a specified scalar action of the
enveloping centre occurs on only finitely many equivalence classes of
irreducible finite-dimensional unitary representations. The scalar action is
required on the whole Harish-Chandra module. -/
def CompactInfinitesimalCharacterFinitenessStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), CompactSpace G →
    ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      ∃ (m : ℕ) (reps : Fin m → HilbertRepresentation.{v, w} G),
        (∀ i, (reps i).IsIrreducible ∧ (reps i).IsUnitary ∧
          FiniteDimensional ℂ (reps i).Space ∧
          HasInfinitesimalCharacterOnHarishChandraModule R (reps i).toFrechet χ) ∧
        ∀ σ : HilbertRepresentation.{v, w} G, σ.IsIrreducible → σ.IsUnitary →
          FiniteDimensional ℂ σ.Space →
          HasInfinitesimalCharacterOnHarishChandraModule R σ.toFrechet χ →
          ∃ i, σ.IsEquivalent (reps i)

end Langlands.RealReductive

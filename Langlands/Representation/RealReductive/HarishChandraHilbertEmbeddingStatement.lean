import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # Hilbert embeddings from intertwiners of Harish-Chandra modules -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w₁ w₂

/-- A nonzero linear map of Harish-Chandra modules from an irreducible admissible
unitary representation to an admissible unitary representation gives a linear
isometric embedding intertwining the full real reductive group. -/
def HarishChandraHilbertEmbeddingStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v, w₁} G) (σ : HilbertRepresentation.{v, w₂} G),
    IsAdmissibleLC π.action R.maximalCompact → IsAdmissibleLC σ.action R.maximalCompact →
    π.IsUnitary → σ.IsUnitary → π.IsIrreducible →
    ∀ T : harishChandraSpace R π.toFrechet →ₗ[ℂ] harishChandraSpace R σ.toFrechet,
      T ≠ 0 →
      (∀ k x, T (harishChandraKAction R π.toFrechet k x) =
        harishChandraKAction R σ.toFrechet k (T x)) →
      (∀ X x, T (harishChandraLieAction R π.toFrechet X x) =
        harishChandraLieAction R σ.toFrechet X (T x)) →
      ∃ e : π.Space →ₗᵢ[ℂ] σ.Space, ∀ g x, e (π.action g x) = σ.action g (e x)

end Langlands.RealReductive

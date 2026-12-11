import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotient

/-! # Harish-Chandra vectors in a closed orthogonal quotient -/

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The orthogonal quotient by a closed invariant subspace is admissible.
Its Harish-Chandra map is surjective, has the expected kernel, and intertwines both actions. -/
def HilbertOrthogonalQuotientStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (V : HilbertRepresentation.{v, w} G)
    (S : Submodule ℂ V.Space) [CompleteSpace S]
    (hS : ∀ g x, x ∈ S → V.action g x ∈ S),
    IsAdmissibleLC V.action R.maximalCompact →
    let Q := V.orthogonalQuotient S hS
    IsAdmissibleLC Q.action R.maximalCompact ∧
      ∃ q : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R Q.toFrechet,
        (∀ x, (q x).val = Sᗮ.orthogonalProjectionOnto x.val) ∧ Function.Surjective q ∧
        LinearMap.ker q = S.comap (harishChandraSpace R V.toFrechet).subtype ∧
        (∀ k x, q (harishChandraKAction R V.toFrechet k x) =
          harishChandraKAction R Q.toFrechet k (q x)) ∧
        (∀ X x, q (harishChandraLieAction R V.toFrechet X x) =
          harishChandraLieAction R Q.toFrechet X (q x))

end Langlands.RealReductive

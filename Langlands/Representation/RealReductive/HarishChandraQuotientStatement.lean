import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # Harish-Chandra vectors in a Hilbert quotient -/

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An equivariant Hilbert quotient with a bounded section of an admissible representation is
admissible. Its surjection on Harish-Chandra vectors commutes with both algebraic actions. -/
def HarishChandraQuotientStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (V : HilbertRepresentation.{v, w} G)
    (Q : HilbertRepresentation.{v, w'} G),
    IsAdmissibleLC V.action R.maximalCompact →
    ∀ (p : V.Space →L[ℂ] Q.Space) (s : Q.Space →L[ℂ] V.Space),
      (∀ y, p (s y) = y) →
      (∀ g x, p (V.action g x) = Q.action g (p x)) →
      IsAdmissibleLC Q.action R.maximalCompact ∧
      ∃ q : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R Q.toFrechet,
        (∀ x, (q x).val = p x.val) ∧ Function.Surjective q ∧
        (∀ k x, q (harishChandraKAction R V.toFrechet k x) =
          harishChandraKAction R Q.toFrechet k (q x)) ∧
        (∀ X x, q (harishChandraLieAction R V.toFrechet X x) =
          harishChandraLieAction R Q.toFrechet X (q x))

end Langlands.RealReductive

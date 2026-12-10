import Langlands.Representation.Archimedean.HarishChandraPair

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
universe uK uL uV

set_option autoImplicit false

/-- Pullback by `D` and postcomposition by `A` induce a unique operator on the relative
`(𝔤, K)` cohomology. For an automorphism the pullback uses the inverse twist maps and
the coefficient map implements the forward twist. -/
def EquivariantTwistedCohomologyOperatorStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (P : HarishChandraPair K L) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (θK : K →* K) (D : L →ₗ⁅ℂ⁆ L)
    (A : V →ₗ[ℂ] V),
    (∀ X ∈ P.kAlgebra, D X ∈ P.kAlgebra) →
    (∀ (k : K) (X : L), D (P.ad k X) = P.ad (θK k) (D X)) →
    (∀ (k : K) (v : V), A (ρ (θK k) v) = ρ k (A v)) →
    (∀ (X : L) (v : V), A (π (D X) v) = π X (A v)) →
    ∀ q : ℕ, ∃! T : P.cohomology ρ π q →ₗ[ℂ] P.cohomology ρ π q,
      ∀ c c' : P.cocycles ρ π q,
        c'.val = A.compAlternatingMap (c.val.compLinearMap D.toLinearMap) →
        T (Submodule.Quotient.mk c) = Submodule.Quotient.mk c'

end Langlands.Archimedean

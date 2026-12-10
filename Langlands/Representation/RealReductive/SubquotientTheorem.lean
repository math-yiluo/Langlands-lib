import Langlands.Representation.Archimedean.HolomorphicInducedFamily
import Langlands.Representation.Archimedean.StandardQuotientFactorization
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType

/-! # The subquotient theorem for linear real reductive groups -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- For a linear real reductive group of inner type, the Harish-Chandra module
of an irreducible admissible Hilbert representation is a subquotient of a
minimal principal series with finite-dimensional irreducible inducing type.
This is the principal-series subquotient formulation of Wallach 1988, 4.2.1–4.2.3,
printed pp. 112–113. -/
def SubquotientTheoremStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v, w} G),
    R.IsInnerType → π.IsIrreducible →
    Langlands.Archimedean.IsAdmissible π.action R.maximalCompact →
    ∃ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual),
      IsMinimalParabolicPair P ∧ σ.IsIrreducible ∧ FiniteDimensional ℂ σ.Space ∧
      let induced := P.normalizedInduction σ ν
      let V := harishChandraSpace R π.toFrechet
      let I := harishChandraSpace R induced.toFrechet
      ∃ (ρV : Representation ℂ R.maximalCompact V)
        (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
        (ρI : Representation ℂ R.maximalCompact I)
        (dI : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ I),
        IsHarishChandraModuleOf R π.toFrechet ρV dV ∧
          IsHarishChandraModuleOf R induced.toFrechet ρI dI ∧
          ∃ (W : Submodule ℂ I) (hW : IsGKSubmodule ρI dI W) (q : W →ₗ[ℂ] V),
            IsGKSubquotientMap ρV dV hW q

end Langlands.RealReductive

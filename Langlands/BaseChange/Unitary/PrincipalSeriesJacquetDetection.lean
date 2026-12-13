import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Representation.Jacquet.Coinvariants

/-! # Detection of an unramified principal series by Jacquet coinvariants -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe uG uV

/-- An irreducible smooth representation whose unnormalized Jacquet module has nonzero,
finite-dimensional invariants under the torus level embeds into an unramified principal
series when the Levi of the Borel is abelian. -/
def BorelData.JacquetDetection {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (B : BorelData G) : Prop :=
  (∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a) →
  ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
    IsSmooth ρ → ρ.IsIrreducible →
    let E := fixedVectors (Jacquet.action ρ B.borel.U B.borel.M B.borel.normalizes)
      B.torusLevel.subgroup
    Module.Finite ℂ E → Nontrivial E →
      ∃ (χ : B.UnramifiedCharacter) (i : ρ.IntertwiningMap (B.principalSeries χ).representation),
        Function.Injective i

end Langlands.BaseChange.Unitary.PrincipalSeries

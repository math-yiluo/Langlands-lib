import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries

/-! # Spherical trace on a subrepresentation of an unramified principal series -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open MeasureTheory HarmonicAnalysis
open scoped Classical

universe uG uV

/-- The eigenvalue on the principal series gives the twisted trace on a spherical
subrepresentation for any twist normalized on the fixed vectors. -/
def BorelData.SphericalTrace {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (B : BorelData G) : Prop :=
  (∀ g : G, ∃ k ∈ B.level.subgroup, g * k ∈ B.borel.P) →
  ∀ (μ : Measure G) [μ.IsHaarMeasure] (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V),
    (∀ v ∈ fixedVectors ρ B.level.subgroup, A v = v) →
    ∀ (χ : B.UnramifiedCharacter) (i : ρ.IntertwiningMap (B.principalSeries χ).representation),
      Function.Injective i → ∀ (f : SchwartzBruhat G) (a : ℂ),
      f ∈ Hecke.TestFunction.biInvariant B.level.subgroup B.level.subgroup →
      (∀ v ∈ fixedVectors (B.principalSeries χ).representation B.level.subgroup,
        Hecke.integratedAction μ (B.principalSeries χ).representation (B.principalSeries χ).2 f v =
          a • v) →
      twistedDistribution μ ρ hρ A f = if Nontrivial (fixedVectors ρ B.level.subgroup) then a else 0

end Langlands.BaseChange.Unitary.PrincipalSeries

import Langlands.Representation.RealReductive.KFiniteMultiplierLimitStatement
import Langlands.Representation.RealReductive.RegularOrbitalApproximationStatement
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalStatement
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationStatement

/-!
# Orbital integrals of functions with the traces of a central measure on `K`, from the density
theorem and multipliers

The implication from the separation of regular orbital integrals by tempered characters
(`TemperedOrbitalSeparationStatement`), Casimir multipliers tending to the identity
(`KFiniteMultiplierLimitStatement`) and smooth invariant approximations of regular orbital
integrals (`RegularOrbitalApproximationStatement`) to `RegularizedMeasureOrbitalStatement`
(Clozel–Labesse 2011, Theorem 2.2 and Lemma 3.2, for `θ = 1`).
-/

noncomputable section

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Orbital integrals of functions with the traces of a central measure on `K`, from the
density theorem and multipliers.** If
* regular orbital integrals of Schwartz functions on `⁰G` are separated by the characters of
  irreducible tempered representations (`TemperedOrbitalSeparationStatement R`);
* there are Casimir multipliers `α_j` whose regularizations `a_{α_j}` of `K`-finite densities
  on `K` and of bi-`K`-finite test functions tend to `a` as distributions
  (`KFiniteMultiplierLimitStatement R`, for the given Borel measurable structure on
  `⊤ : Subgroup G`); and
* regular orbital integrals are limits of integrals against smooth functions that annihilate
  the test functions with vanishing regular orbital integrals, with the stated limits on
  central functions on `K` (`RegularOrbitalApproximationStatement R`),

then `RegularizedMeasureOrbitalStatement R` holds. -/
def RegularizedMeasureOrbitalReductionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  TemperedOrbitalSeparationStatement.{u, v, w} R →
  KFiniteMultiplierLimitStatement.{u, v, w} R →
  RegularOrbitalApproximationStatement R →
  RegularizedMeasureOrbitalStatement.{u, v, w} R

end Langlands.RealReductive

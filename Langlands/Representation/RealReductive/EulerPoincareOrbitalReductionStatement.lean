import Langlands.Representation.RealReductive.CompactSubgroupConjugateStatement
import Langlands.Representation.RealReductive.EulerPoincareFunctionReductionStatement
import Langlands.Representation.RealReductive.EulerPoincareOrbitalStatement
import Langlands.Representation.RealReductive.NonEllipticFixedVectorStatement
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalStatement

/-!
# Euler–Poincaré orbital integrals from Euler–Poincaré functions and regularized measures

The implication from the existence of Euler–Poincaré functions
(`EulerPoincareFunctionReductionStatement`, with its inputs `KFiniteMultiplierStatement` and
`EulerPoincarePrincipleStatement`), the orbital integrals of functions with the traces of a
central measure on `K` (`RegularizedMeasureOrbitalStatement`) and two facts of structure theory
(`NonEllipticFixedVectorStatement`, `CompactSubgroupConjugateStatement`) to the Euler–Poincaré
orbital integrals `EulerPoincareOrbitalStatement` (Clozel–Labesse 2011, Lemma 3.2 and
Proposition 3.3, with `θ = 1`).
-/

noncomputable section

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Euler–Poincaré orbital integrals from Euler–Poincaré functions and regularized
measures.** If

* Euler–Poincaré functions with support in any neighbourhood of `K` exist
  (`EulerPoincareFunctionReductionStatement`, an implication from `KFiniteMultiplierStatement`
  and `EulerPoincarePrincipleStatement`), for the given Borel measurable structure on
  `⊤ : Subgroup G`;
* `KFiniteMultiplierStatement R` and `EulerPoincarePrincipleStatement R` hold;
* the orbital integrals of a test function with the traces of `φ dk` are those of
  `RegularizedMeasureOrbitalStatement R`;
* without elliptic regular elements every `Ad(k)`, `k` in the identity component of `K`, fixes a
  non-zero vector of `𝔭`
  (`NonEllipticFixedVectorStatement R`); and
* compact subgroups of `G` are conjugate into `K` (`CompactSubgroupConjugateStatement R`),

then `EulerPoincareOrbitalStatement R` holds. -/
def EulerPoincareOrbitalReductionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  EulerPoincareFunctionReductionStatement.{u, v, w, w₂} R →
  KFiniteMultiplierStatement.{u, v, w} R →
  EulerPoincarePrincipleStatement.{u, v, w, w₂} R →
  RegularizedMeasureOrbitalStatement.{u, v, w} R →
  NonEllipticFixedVectorStatement R →
  CompactSubgroupConjugateStatement R →
  EulerPoincareOrbitalStatement.{u, v, w, w₂} R

end Langlands.RealReductive

import Langlands.Representation.RealReductive.CartanTubeNeighborhoodStatement
import Langlands.Representation.RealReductive.EulerPoincareFunctionReductionStatement
import Langlands.Representation.RealReductive.TraceCasimirFormStatement

/-!
# Euler–Poincaré functions from the trace Casimir form

This file states that `EulerPoincareFunctionReductionStatement` follows from two facts about
the Casimir forms of a real reductive group: the involution-invariant trace form is the form of
a Casimir form (`TraceCasimirFormStatement`), and every neighbourhood of the maximal compact
subgroup `K` contains the Cartan tubes of small radius (`CartanTubeNeighborhoodStatement`).
-/

noncomputable section

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Euler–Poincaré functions from the trace Casimir form.** If some Casimir form of `R` has
the involution-invariant trace form `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` as its form
(`TraceCasimirFormStatement`) and every neighbourhood of `K` contains the Cartan tubes of small
radius of every Casimir form (`CartanTubeNeighborhoodStatement`), then
`EulerPoincareFunctionReductionStatement R` holds: the Casimir multipliers, the Euler–Poincaré
principle and inner type give, for every finite-dimensional representation `F`, every Haar
measure on `G` and every neighbourhood `W` of `K`, a smooth, compactly supported, bi-`K`-finite
function with support in `W` whose trace on every admissible representation `π` of finite
length is `ep(𝔤, K; π ⊗ F)`.

The trace form is used because `KFiniteMultiplierStatement` needs a Casimir form `B` together
with a basis adapted to `B` whose Casimir element is central, and centrality is known for bases
orthonormal for the trace form; the Cartan tubes are used because clause (M3) of
`KFiniteMultiplierStatement` bounds supports by Cartan tubes of `B`. -/
def EulerPoincareFunctionCasimirFormStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  TraceCasimirFormStatement R → CartanTubeNeighborhoodStatement R →
    EulerPoincareFunctionReductionStatement.{u, v, w, w₂} R

end Langlands.RealReductive

import Langlands.Cohomology.SingularCochainSheaf.Basic
import Mathlib.Topology.Compactness.Paracompact

/-! # Global sections of the sheafified singular cochains on a paracompact Hausdorff space -/

namespace Langlands.Cohomology

open CategoryTheory SingularCochainSheaf

universe u

/-- On a paracompact Hausdorff space `X`, the map from the complex of `M`-valued singular
cochains of `X` to the global sections of its degreewise sheafification is a
quasi-isomorphism. -/
def SingularCochainGlobalSectionsStatement : Prop :=
  ∀ (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R),
    QuasiIso (globalComparison R M X)

end Langlands.Cohomology

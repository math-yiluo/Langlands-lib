import Langlands.Cohomology.SingularCochainSheaf.Basic
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # The sheafified singular cochains resolve the constant sheaf -/

namespace Langlands.Cohomology

open CategoryTheory SingularCochainSheaf

universe u

/-- On a strongly locally contractible space `X`, the augmentation of the sheafified complex of
`M`-valued singular cochains by the constant sheaf of `M` is a quasi-isomorphism of complexes
of sheaves of `R`-modules. -/
def SingularCochainSheafResolutionStatement : Prop :=
  ∀ (X : TopCat.{u}) [StronglyLocallyContractibleSpace X] (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R),
    QuasiIso (augmentation R M X)

end Langlands.Cohomology

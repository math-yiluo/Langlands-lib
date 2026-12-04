import Langlands.Cohomology.SingularCochainSheaf.Basic
import Mathlib.Topology.Homotopy.Contractible

/-! # Singular cochains of a contractible space -/

namespace Langlands.Cohomology

open CategoryTheory SingularCochainSheaf

universe u

/-- On a contractible space `Y`, the augmentation of the complex of `M`-valued singular cochains
by the constant functions is a quasi-isomorphism: the singular cohomology of `Y` with
coefficients in `M` is `M` in degree zero and vanishes in positive degrees. -/
def ContractibleSingularCochainStatement : Prop :=
  ∀ (Y : TopCat.{u}) [ContractibleSpace Y] (R : Type u) [CommRing R] (M : ModuleCat.{u} R),
    QuasiIso (spaceAugmentation R M Y)

end Langlands.Cohomology

import Langlands.Cohomology.SingularCochainSheaf.Basic
import Mathlib.Topology.Compactness.Paracompact

/-! # Acyclicity of the sheafified singular cochains on a paracompact Hausdorff space -/

namespace Langlands.Cohomology

open CategoryTheory CategoryTheory.Limits SingularCochainSheaf

universe u

/-- On a paracompact Hausdorff space `X`, every term of the sheafified complex of `M`-valued
singular cochains has vanishing positive ordinary sheaf cohomology. -/
def SingularCochainSheafAcyclicStatement : Prop :=
  ∀ (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R) (k q : ℕ),
    IsZero ((TopologicalDerivedSections.ordinaryCohomology X R (q + 1)).obj
      ((sheafComplex R M X).X k))

end Langlands.Cohomology

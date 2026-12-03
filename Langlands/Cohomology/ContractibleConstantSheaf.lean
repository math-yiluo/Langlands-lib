import Langlands.Cohomology.TopologicalDerivedSections
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Higher cohomology of constant sheaves on contractible spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Langlands.Cohomology

/-- A constant module sheaf on a contractible, strongly locally contractible
paracompact Hausdorff space has zero higher ordinary cohomology. -/
def ContractibleConstantSheafAcyclicityStatement : Prop :=
  ∀ (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] [ContractibleSpace X]
    [StronglyLocallyContractibleSpace X] (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R) (n : ℕ),
    IsZero ((TopologicalDerivedSections.ordinaryCohomology X R (n + 1)).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj M))

end Langlands.Cohomology

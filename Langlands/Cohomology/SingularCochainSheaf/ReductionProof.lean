import Langlands.Cohomology.SingularCochainSheaf.ReductionStatement
import Langlands.Cohomology.AcyclicResolution.ComparisonProof
import Langlands.Cohomology.AcyclicResolution.LiftProof

/-! # Proof of the reduction to the singular-cochain comparison -/

noncomputable section

namespace Langlands.Cohomology

open CategoryTheory CategoryTheory.Limits SingularCochainSheaf TopologicalSpace

universe u

/-- The acyclicity of constant module sheaves on contractible, strongly locally contractible
paracompact Hausdorff spaces follows from the four singular-cochain statements. -/
theorem contractibleConstantSheafAcyclicityReduction :
    ContractibleConstantSheafAcyclicityReductionStatement.{u} := by
  intro hC hR hA hG X _ _ _ _ R _ M n
  let F := Sheaf.CompactSupport.globalSections (X := X) (R := R)
  let A : TopCat.Sheaf (ModuleCat.{u} R) X :=
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj M
  have hε : QuasiIso (augmentation R M X) := hR X R M
  let I : InjectiveResolution A := injectiveResolution A
  obtain ⟨φ, hφ⟩ := (resolutionLiftStatement _ A (sheafComplex R M X) (augmentation R M X) hε I).1
  have hcomp := acyclicResolutionComparisonStatement _ _ F A (sheafComplex R M X)
    (augmentation R M X) hε (fun i q => hA X R M i q) I φ hφ
  have h1 := hcomp.2 (n + 1)
  refine IsZero.of_iso ?_ (@asIso _ _ _ _ _ h1).symm
  have := hG X R M
  refine IsZero.of_iso ?_
    (asIso (HomologicalComplex.homologyMap (globalComparison R M X) (n + 1))).symm
  have : ContractibleSpace ((Opens.toTopCat X).obj ⊤) :=
    (TopCat.homeoOfIso (Opens.inclusionTopIso X)).contractibleSpace
  have := hC ((Opens.toTopCat X).obj ⊤) R M
  refine IsZero.of_iso ?_
    (asIso (HomologicalComplex.homologyMap (spaceAugmentation R M _) (n + 1))).symm
  exact HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by omega)

end Langlands.Cohomology

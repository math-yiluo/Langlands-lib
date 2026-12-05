import Langlands.Cohomology.ArtinComparison.ComplexCurveProjection
import Langlands.Cohomology.ContractibleConstantSheafProof

/-! # Constant-coefficient cohomology of punctured complex curves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.Cohomology.OpenMayerVietoris
open Langlands.Sheaf

set_option autoImplicit false

namespace Langlands.Cohomology.ArtinComparison

/-- Ordinary cohomology of a punctured complex curve with finite constant coefficients
vanishes above degree one and is finite in degrees zero and one. -/
theorem puncturedCurveCohomology : PuncturedCurveCohomologyStatement := by
  intro Y _ hY R _ M _
  obtain ⟨hHausdorff, Ψ, hΨ⟩ := exists_finiteBranchedCover_complexPoints Y hY
  let X := complexPoints Y
  let C := (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).obj M
  let I := injectiveResolution (LocallyConstantFunctions.sheaf X R M)
  obtain ⟨hvanish, hfinite₁, hfinite₀⟩ := PlaneBranchedCover.good_top I hΨ
  obtain ⟨e⟩ := ContractibleConstantSheafProof.nonempty_iso X R M
  let cohomologyIso (n : ℕ) :
      H I n ⊤ ≅ (TopologicalDerivedSections.ordinaryCohomology X R n).obj C :=
    isoOrdinaryTop I n ≪≫ (TopologicalDerivedSections.ordinaryCohomology X R n).mapIso e
  refine ⟨fun n => ?_, Finite.of_equiv _ (cohomologyIso 0).toLinearEquiv.toEquiv,
    Finite.of_equiv _ (cohomologyIso 1).toLinearEquiv.toEquiv⟩
  have : Subsingleton (H I (n + 2) ⊤) :=
    ⟨fun a b => (hvanish n a).trans (hvanish n b).symm⟩
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (cohomologyIso (n + 2)).symm

end Langlands.Cohomology.ArtinComparison

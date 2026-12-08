import Langlands.Cohomology.DivisibleSystem.PowerReductionTransport
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantScalarCokernel
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel

/-! # Scalar reduction transitions on smooth Harris coefficient models -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Cohomology Langlands.Cohomology.PowerReductionRefinement
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Shimura.PEL.HarrisKottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {F : Type} [Field F] [NumberField F] {v : Global.FinitePlace F}
variable {Y : Over (Spec (.of F))} {R : Type} [CommRing R]
variable {D : ℕᵒᵖ ⥤ ModuleSheaf Y.left R} (M : CMHarrisCoefficientModel v Y D)
variable {a : R} {r : ℕ → ℕ}

/-- Scalar reduction transitions on the generic fibre give the same scalar
cokernel transitions on the smooth trait model. -/
theorem CMHarrisCoefficientModel.powerCokernelSystem (hD : IsPowerCokernelSystem a D r) :
    IsPowerCokernelSystem a M.coefficients r := by
  have : Smooth M.model.hom := M.smooth
  have hI := IsPowerCokernelSystem.ofIso M.genericComparison hD
  intro n m h
  let g := M.coefficients.map (homOfLE h).op
  let A := M.coefficients.obj (op m)
  let I := inverseImage M.genericInclusion R
  obtain ⟨w, ⟨hc⟩⟩ := hI n m h
  have hs : I.map (a ^ r n • 𝟙 A) = a ^ r n • 𝟙 (I.obj A) := by
    rw [Functor.map_smul, I.map_id]
  let hc' := CokernelCofork.isColimitOfIsColimitOfIff' hc (I.map (a ^ r n • 𝟙 A))
    (by intro Z φ; rw [hs]; exact Iff.rfl)
  exact isScalarCokernel_of_inverseImage M.genericInclusion
    (fun hG => inverseImage_map_bijective_of_smoothTrait Y.hom M.model.hom
      M.genericInclusion M.genericPullback hG)
    (M.finiteLocallyConstant _) (M.finiteLocallyConstant _) (a ^ r n) g
    (by rw [hs]; exact w) hc'

/-- The scalar reduction transitions on the model also give the same
cokernel transitions after inverse image, including on the special fibre. -/
theorem CMHarrisCoefficientModel.powerCokernelSystem_inverseImage (hD : IsPowerCokernelSystem a D r)
    {Z : Scheme.{0}} (f : Z ⟶ M.model.left) :
    IsPowerCokernelSystem a (M.coefficients ⋙ inverseImage f R) r :=
  IsPowerCokernelSystem.map (inverseImage f R)
    (fun _ A => by rw [Functor.map_smul, (inverseImage f R).map_id A])
    (M.powerCokernelSystem hD)

/-- Identify a coarse model stage with the cokernel of scalar multiplication
on the fine stage along its original transition. -/
def CMHarrisCoefficientModel.scalarCokernelIso (hD : IsPowerCokernelSystem a D r)
    {n m : ℕ} (h : n ≤ m) :
    cokernel (a ^ r n • 𝟙 (M.coefficients.obj (op m))) ≅ M.coefficients.obj (op n) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (M.powerCokernelSystem hD n m h).choose_spec.some

/-- The quotient projection in the cokernel comparison is the original
transition of the model system. -/
@[reassoc]
theorem CMHarrisCoefficientModel.scalarCokernelIso_π (hD : IsPowerCokernelSystem a D r)
    {n m : ℕ} (h : n ≤ m) :
    cokernel.π (a ^ r n • 𝟙 (M.coefficients.obj (op m))) ≫ (M.scalarCokernelIso hD h).hom =
      M.coefficients.map (homOfLE h).op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (a ^ r n • 𝟙 (M.coefficients.obj (op m))))
    (M.powerCokernelSystem hD n m h).choose_spec.some WalkingParallelPair.one

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

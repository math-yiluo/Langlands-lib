import Langlands.AbelianScheme.ArtinianHodgeFunctionClasses
import Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeqPairsH1

/-! # All-pairs structure classes on the cover of the de Rham cochains -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Modules CechResolution
open Langlands.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) (U : Scheme.AffineOpenCover.{u} X) [Finite U.I₀]

/-- Order the indices of a finite affine cover for the all-pairs comparison, keeping
its open images and all of its tuple intersections. -/
def orderedCoverOfAffineCover : X.OrderedAffineCover :=
  letI := Fintype.ofFinite U.I₀
  { ι := U.I₀
    instLinearOrder := LinearOrder.lift' (Fintype.equivFin U.I₀) (Fintype.equivFin U.I₀).injective
    U := coverOpens U
    isAffineOpen := fun i => isAffineOpen_opensRange (U.f i)
    iSup_eq_top := U.openCover.iSup_opensRange }

variable (z : allPairsCocycles (OModulePresheaf.ofModules f (structureSheaf X))
  (orderedCoverOfAffineCover U))

/-- The all-pairs cocycle in the structure-sheaf coordinates of the explicit
de Rham complex. -/
def structureCocycleOfAllPairs : structureCocycles f U :=
  (structureCocycleEquiv f U 0).symm
    (AllSeq.allPairsCocycle f (orderedCoverOfAffineCover U) (structureSheaf X) z)

lemma structureCocycleOfAllPairs_apply (σ : Fin 2 → U.I₀) :
    (structureCocycleOfAllPairs f U z).val σ =
      AllSeq.allPairsCochain f (orderedCoverOfAffineCover U) (structureSheaf X) z.1 σ :=
  rfl

variable [IsSeparated f]

local instance : (structureSheaf X).IsQuasicoherent :=
  CechDegreeOne.isQuasicoherent_unit X

/-- The function class used by the degree-one Hodge sequence agrees with the
derived class of each all-pairs cocycle on the same affine cover. -/
theorem functionCocycleClass_structureCocycleOfAllPairs :
    functionCocycleClass f U 0 (structureCocycleOfAllPairs f U z) =
      allPairsH1Map f (orderedCoverOfAffineCover U) (structureSheaf X) z := by
  let := Fintype.ofFinite U.I₀
  let c := AllSeq.canonicalClass f (coverOpens U) U.openCover.iSup_opensRange
    (fun i => isAffineOpen_opensRange (U.f i)) 0
  let w := AllSeq.allPairsCocycle f (orderedCoverOfAffineCover U) (structureSheaf X) z
  change c (structureCocycleEquiv f U 0 ((structureCocycleEquiv f U 0).symm w)) = _
  exact (congrArg c ((structureCocycleEquiv f U 0).apply_symm_apply w)).trans
    (AllSeq.cohomologyIso_allPairsCocycle f (orderedCoverOfAffineCover U) (structureSheaf X) z)

end Langlands.AlgebraicGeometry.AffineCechDeRham

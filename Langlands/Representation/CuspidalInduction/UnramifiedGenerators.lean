import Langlands.Representation.CuspidalInduction.StrictThreshold
import Langlands.Geometry.Building.KPLocalMoyPrasadGroups
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.Geometry.Building.QuasiSplitDerivativeAffineRootsProof

/-! Formula (2.1) over the actual inertia fixed field. Both gradients
use exactly the same threshold. A strict term can be generated using
the individual strict inequalities, also at zero. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj NNReal
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.LocalGalois.Separable
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)

theorem gradients :
    AffineRootSystem.derivativeRoots B.affineRoots = Set.range (rootForm B.i) :=
  quasiSplitDerivativeAffineRoots (inertiaFixedField F) (MaximalUnramified.valuation F)
    (MaximalUnramified.valuation_surjective F)
    (MaximalUnramified.valuationSubring_isHenselian F) H
    (MaximalUnramified.isQuasiSplit F B.isConnectedReductive) B.S B.i B.isMaximalSplitTorus
    B.apartment B.centralizer B.isOmegaCompatible

def weakGroup :=
  closedBound (k := UnramifiedClosure F) (G := H) B (B.centralizerTorusImage hT)

def strictGroup :=
  openBound (k := UnramifiedClosure F) (G := H) B (B.centralizerTorusImage hT)

theorem weak_eq (x : B.Apartment) (r : ℝ≥0) :
    B.moyPrasad hT x r = weakGroup B hT x r := by
  exact (B.moyPrasad_eq_sup_iSup hT x r).trans (congrArg (B.centralizerTorusImage hT r ⊔ ·)
    (generated (k := UnramifiedClosure F) (G := H) B (MaximalUnramified.exists_order_eq_one F) (gradients B) x r.coe_nonneg))

theorem strict_eq (x : B.Apartment) (r : ℝ≥0) :
    above (B.moyPrasad hT x) r = strictGroup B hT x r := by
  exact threshold_of_eq (k := UnramifiedClosure F) (G := H) B x r
    (B.centralizerTorusImage hT) (B.moyPrasad hT x) (weak_eq B hT x)

theorem strict_mem (x : B.Apartment) (r : ℝ≥0) (g : rationalPoints H) :
    g ∈ strictGroup B hT x r ↔ ∃ t > r, g ∈ weakGroup B hT x t := by
  simp only [← weak_eq, ← strict_eq]
  exact mem_above (B.moyPrasad_antitone hT x) r g

end CuspidalInduction.OrdinaryDepth

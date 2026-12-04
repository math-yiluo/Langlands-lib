import Langlands.Geometry.Building.KPConcaveMoyPrasadModelExistence
import Langlands.Geometry.Building.KPConcaveOrdinaryDepthReduction
import Langlands.Geometry.Building.KPConcaveTranslation
import Langlands.BruhatTits.IntegralModels.ConcaveOrdinaryModelExistence

/-! # Reduction of finite concave model existence to the residue step of the ordered cell -/

universe u

open AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-- The residue step of the cell factorization holds for all building data. -/
def CellFactorizationStepStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom G.X.hom]
    (B : MaximalUnramified.BuildingData F G) (hT : IsTorus B.centralizer.Z) (x : B.Apartment),
    CellFactorizationStep B hT x

/-- The residue step gives `DepthMoyPrasadCellFactorizationStatement` by induction over the
integer truncations. -/
theorem depthMoyPrasadCellFactorization_of_step (hstep : CellFactorizationStepStatement.{u}) :
    DepthMoyPrasadCellFactorizationStatement.{u} := by
  intro F _ _ _ _ G _ B hT x g hg hnn
  exact cellFactorizationAt_of_step B hT x (hstep F G B hT x) g hg hnn

/-- Ordinary representatives and apartment translation reduce finite concave depths
to the nonnegative ordinary model construction, which needs only the residue step. -/
theorem unramifiedConcaveModelExistence_of_cellFactorizationStep
    (hstep : CellFactorizationStepStatement.{u}) :
    UnramifiedConcaveModelExistenceStatement.{u} := by
  intro F _ _ _ _ G _ B hT x f hf hfin
  obtain ⟨g, hg, hfg⟩ := exists_ordinary_depthMoyPrasad_eq F B hT x f hf hfin
  obtain ⟨y, h, hh, hn, hgh⟩ := exists_nonnegative_ordinary_depthMoyPrasad_eq B hT x g hg
  obtain ⟨M, hM, hpts⟩ :=
    exists_smoothModel_of_nonnegative_concave B hT y (hstep F G B hT y) h hh hn
  exact ⟨M, hM, hpts.trans (hfg.trans hgh).symm⟩

end Langlands.Geometry.Building

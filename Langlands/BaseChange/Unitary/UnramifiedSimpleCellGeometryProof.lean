import Langlands.BaseChange.Unitary.RationalBorelSimpleCell
import Langlands.BaseChange.Unitary.UnramifiedSimpleReflectionsProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellGeometry

/-! # Simple Bruhat cells for unramified principal series -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The nonidentity cell of the minimal enlargement of the Borel along a simple root. -/
theorem unramifiedSimpleCellGeometry (R : RootData T) [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) :
    UnramifiedSimpleCellGeometry R M D := by
  intro i hi n hn
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono
  obtain ⟨ν, hν, hP⟩ := D.exists_borelCocharacter
  have hw := D.mem_simpleRelativeReflections ν hν hP hi
  rw [← hn, BorelData.WeylRepresentative.classOf, RationalRootModel.relativeWeylEquiv,
    QuotientGroup.congr_symm, QuotientGroup.congr_mk] at hw
  refine D.simple_cell_of_lift ν hν hP _ n ?_ hw
  exact M.points.apply_symm_apply _

end Langlands.BaseChange.Unitary.PrincipalSeries

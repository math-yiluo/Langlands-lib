import Langlands.Endoscopy.SimultaneousTransfer.TowerIncidence
import Langlands.Endoscopy.SimultaneousTransfer.ChartCriterion

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

open Langlands.GroupScheme
open scoped PointInstances
universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}

namespace LeviTowers

variable (A : Z.LeviTowers) (coh : Z.X.D.Coherent) (d : DescentLaws.{u})
  {T : Type z} [TopologicalSpace T] (C : OrbitParameter Z.X.α T)

/-- The grading given by the common fixed Lie dimension and the rational
Weyl group action on the source, using joint kernels for cuspidality. -/
abbrev chartGrading : Z.Grading := (A.withDegree.withWeyl coh).grading d

/-- Parameters in the closure of the image of elliptic common regular
points of the distinguished Levi. -/
def ellipticClosure (p : Z.Proper) : Set T :=
  closure {t | ∃ q : (Z.sourceLevi p).L.regular,
    EllipticAt (Z.M p).α q.val.val ∧ C.value ((Z.sourceLevi p).L.ambient q).val = t}

/-- Local data for the source only over the closures of the elliptic images. -/
def PatchesAtElliptic : Prop :=
  ∀ p ∈ A.reps, ∀ t ∈ ellipticClosure C p,
    Nonempty ((A.chartGrading coh d).SourceNeighborhood C p t) ∨
    Nonempty ((A.chartGrading coh d).Sections C p t)

variable {A coh d C}

theorem SourceCharts.patches (src : A.SourceCharts) (ss : LeviSemisimpleDescentStatement.{u})
    (h : A.PatchesAtElliptic coh d C) : (A.chartGrading coh d).SourcePatches C := by
  intro p hp t
  by_cases ht : t ∈ ellipticClosure C p
  · refine Or.inr ((h p hp t ht).imp_right fun sec => ⟨?_, sec⟩)
    exact A.withDegree.covariant p coh d (src.separation ss p hp)
  left
  intro a
  have hnear : (ellipticClosure C p)ᶜ ∈ 𝓝 t := isClosed_closure.isOpen_compl.mem_nhds ht
  filter_upwards [hnear] with s hs
  rintro (q | q) hq
  · by_contra ne
    have hi := A.withDegree.interior_of_ne p coh d a q ne
    have he := A.withDegree.elliptic_of_interior p ss (src.complete p hp) q hi
    exact hs (subset_closure ⟨q, he, hq⟩)
  · rfl

end LeviTowers

namespace ChartCriterion

/-- Assemble the local comparison using a geometric list of twisted charts,
with local source descent restricted to the closures of elliptic images. -/
def of_geometry {R : RowLaws.{u}} (A : Z.LeviTowers)
    (src : A.SourceCharts) (tgt : A.TargetCharts)
    (ss : LeviSemisimpleDescentStatement.{u}) (coh : Z.X.D.Coherent)
    (ambient : Z.EllipticCharts.{u,w,z} R)
    (extension : A.PatchesAtElliptic coh R.toDescentLaws ambient.parameter)
    (lower : Z.LowerCharts.{u,w,z})
    (proper : ∀ p ∈ A.reps, Nonempty (LeviCharts.{u,w,z} R
      (A.chartGrading coh R.toDescentLaws) (lower.existsMatches R.locallyConstant) p)) :
    Z.ChartCriterion.{u,w,z} R :=
  of_towers (A.withDegree.withWeyl coh) (src.incidence ss coh) (tgt.incidence ss coh _)
    ambient (src.patches ss extension) lower proper

end ChartCriterion
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

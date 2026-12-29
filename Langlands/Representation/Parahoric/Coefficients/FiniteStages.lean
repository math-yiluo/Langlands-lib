import Langlands.Representation.Parahoric.Coefficients.StagesInd
import Langlands.Representation.Parahoric.Coefficients.FiniteDimensional
import Langlands.Representation.Parahoric.FiniteComparisons

/-! # Parahoric transitivity on finite-dimensional smooth representations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G L H : Type u} [Group G] [Group L] [Group H]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
  {ι : L →* G} {κ : H →* L} (D : Pair ι) (E : Pair κ)
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hG : InvertibleProOrder k G) (hL : InvertibleProOrder k L)

/-- Restriction in stages on the full finite-dimensional subcategories. -/
def fdStagesRes : fdRes D hG ⋙ fdRes E hL ≅ fdRes (D.stages E) hG :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk (finiteProperty k H)
    ((stagesRes D E hG hL).app N.obj)) (by
      intro X Y f
      apply (finiteProperty k H).ι.map_injective
      exact (stagesRes D E hG hL).hom.naturality f.hom)

theorem fdStagesRes_hom (N : FD k G) :
    ((fdStagesRes D E hG hL).hom.app N).hom = (stagesRes D E hG hL).hom.app N.obj := rfl

theorem fdStagesRes_inv (N : FD k G) :
    ((fdStagesRes D E hG hL).inv.app N).hom = (stagesRes D E hG hL).inv.app N.obj := rfl

variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  (hH : InvertibleProOrder k H) (hD : D.IsProduct) (hE : E.IsProduct)

/-- Transitivity on finite-dimensional induction for genuine closed products. -/
def fdStagesInd : fdInd E hL hH hE ⋙ fdInd D hG hL hD ≅
    fdInd (D.stages E) hG hH (D.stages_isProduct E hD hE) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk (finiteProperty k G)
    ((stagesInd D E hG hL hH).app M.obj)) (by
      intro X Y f
      apply (finiteProperty k G).ι.map_injective
      exact (stagesInd D E hG hL hH).hom.naturality f.hom)

theorem fdStagesInd_hom (M : FD k H) :
    ((fdStagesInd D E hG hL hH hD hE).hom.app M).hom =
      (stagesInd D E hG hL hH).hom.app M.obj := rfl

theorem fdStagesInd_inv (M : FD k H) :
    ((fdStagesInd D E hG hL hH hD hE).inv.app M).hom =
      (stagesInd D E hG hL hH).inv.app M.obj := rfl

end Langlands.Parahoric.Coefficients

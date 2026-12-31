import Langlands.Representation.CuspidalInduction.PurePart
import Langlands.Representation.Parahoric.Coefficients.Change
import Langlands.Representation.Parahoric.Coefficients.Stages

/-! Two comparisons for compact directions. They hold for the actual
restriction functors, independently of the choice of any simple constituents. -/
noncomputable section
namespace CuspidalInduction.Directions
universe uk
variable {κ : Type uk} [Field κ]
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Compact Langlands.Parahoric.Coefficients
open CuspidalInduction.Components
universe u
variable {G L H : Type u} [Group G] [Group L] [Group H]
    [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    {ι : L →* G} {ι₂ : H →* L} (D F : Parahoric.Pair ι) (A : Parahoric.Pair ι₂)
    (hG : InvertibleProOrder κ G) (hL : InvertibleProOrder κ L)

omit [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L] in
theorem same_levi (h : D.Compatible F) (p : D.IsProduct) (q : F.IsProduct) (N : S κ G) :
    active D hG N ↔ active F hG N := by
  unfold active
  let e := SmoothRep.equivOfIso ((changeRes D F hG p q h).app N)
  exact ⟨fun hn => by let _ := hn; exact e.injective.nontrivial,
    fun hn => by let _ := hn; exact e.symm.injective.nontrivial⟩

omit [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L] in
theorem same_space (h : D.Compatible F) (p : D.IsProduct) (q : F.IsProduct) (N : S κ G) :
    purePart D hG N = purePart F hG N :=
  le_antisymm (part_mono fun T _ => (same_levi D F hG h p q T).mp)
    (part_mono fun T _ => (same_levi D F hG h p q T).mpr)

theorem same_projector (h : D.Compatible F) (p : D.IsProduct) (q : F.IsProduct) (N : S κ G) :
    E D hG hL N p = E F hG hL N q := by
  apply Components.ext N hG
  intro T hT i x
  rw [← natural,← natural]
  rcases subsingleton_or_nontrivial ((res D hG).obj T) with hz | hn
  · have z : Subsingleton ((res F hG).obj T) :=
      not_nontrivial_iff_subsingleton.mp fun hf =>
        (not_nontrivial_iff_subsingleton.mpr hz) ((same_levi D F hG h p q T).mpr hf)
    rw [kills _ _ _ _ _ hz,kills _ _ _ _ _ z]
  · rw [on_simple _ _ _ _ T hT hn,on_simple _ _ _ _ T hT ((same_levi D F hG h p q T).mp hn)]

include hL in
theorem stages (N : S κ G) (h : active (D.stages A) hG N) : active D hG N := by
  let _ : Nontrivial ((res (D.stages A) hG).obj N) := h
  obtain ⟨x,hx⟩ := exists_ne (0 : (res (D.stages A) hG).obj N)
  obtain ⟨v,rfl⟩ := (SmoothRep.equivOfIso ((stagesRes D A hG hL).app N)).surjective x
  refine ⟨v.val,0,?_⟩
  intro hz
  have e : v = 0 := Subtype.ext hz
  exact hx (by rw [e,map_zero])

include hL in
theorem specialize (N : S κ G) :
    purePart (D.stages A) hG N ≤ purePart D hG N :=
  part_mono fun T _ => stages D A hG hL T

end CuspidalInduction.Directions

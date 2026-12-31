import Langlands.Representation.CuspidalInduction.CoverGeometry
import Langlands.Representation.CuspidalInduction.GeometryChains
import Langlands.Representation.CuspidalInduction.CommonCuts

/-! The same extra cuts can be used upstairs. At a point of unchanged
grade the lifted offers depend only on the downstairs offers and the
fixed section, irrespective of the list in the refinement. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
open scoped NNReal
variable {κ G E T : Type*} [Field κ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [TopologicalSpace T] [MulAction G T] (D : Geometry G T)
    {q : E →* G} (ext : Extension q)
    (paired : ∀ r s past, Covered D (r := r) s past)
    (inside : ∀ s x z, ∀ y ∈ D.seg x z,
      Along (D.K x s ⊓ D.K y s) (D.K y s) (D.K z s ⊓ D.K y s))

theorem lifted_retains (ret : D.Retains) {r : ℝ≥0}
    (j : SectionAt q (fun x => D.K x r)) :
    letI := MulAction.compHom T q
    (liftedGeometry D j ext (paired r) inside).Retains := by
  let _ := MulAction.compHom T q
  intro b l m h
  have d := ret b l m h
  refine ⟨d.strata,?_⟩
  intro y eq
  ext R
  change (∃ F ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y), FlatLift j (r ≤ b) F R) ↔
    ∃ F ∈ (D.grid b m).C.offers ((D.grid b m).A.cell y), FlatLift j (r ≤ b) F R
  rw [d.offers y eq]

theorem geometries_of_lift [TotallyDisconnectedSpace E]
    (pairs : Subgroup G → Subgroup G → Prop)
    (laws : letI := MulAction.compHom T q
            ∀ i : Splittings D.toDepth q, Laws κ
              (liftedGeometry D i.2 ext (paired i.1) inside) (canonicalRadicals pairs q)) :
    Geometries D.toDepth pairs κ q D.seg := by
  let _ := MulAction.compHom T q
  intro i
  exact ⟨_,rfl,rfl,laws i⟩

end CuspidalInduction.Cover

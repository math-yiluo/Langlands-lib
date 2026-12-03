import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupChartDifference
import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupChartFieldDifference
import Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedChartRestriction

/-! # The chart difference on a represented field restriction -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}}
variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) {Q : Over (Spec (.of K))}
variable (r : ((restrictPresheaf t).obj (G ⋙ forget GrpCat)).RepresentableBy Q)

/-- The monoidal comparison takes the restricted chart difference to the
scheme difference of the restricted chart. -/
theorem restrictedChartHom_difference {U : Over S}
    (a : (schemeYoneda S).obj U ⟶ G ⋙ forget GrpCat) :
    Functor.LaxMonoidal.μ (Over.pullback t) U U ≫
        restrictedChartHom t r (chartDifference a) =
      fieldChartDifference (representedGroup t r) (restrictedChartHom t r a) := by
  let C := (Over.pullback t).obj U
  let V := C ⊗ C
  let m := Functor.LaxMonoidal.μ (Over.pullback t) U U
  let f := restrictedChartHom t r a
  let h := representedGroupHom t r V
  let : GrpObj Q := (representedGroup t r).grp
  let adj := Over.mapPullbackAdj t
  have hfst : (adj.homEquiv V (U ⊗ U)).symm m ≫ fst U U =
      (adj.homEquiv V U).symm (fst C C) := by
    rw [← adj.homEquiv_naturality_right_symm, Functor.Monoidal.μ_fst]
  have hsnd : (adj.homEquiv V (U ⊗ U)).symm m ≫ snd U U =
      (adj.homEquiv V U).symm (snd C C) := by
    rw [← adj.homEquiv_naturality_right_symm, Functor.Monoidal.μ_snd]
  apply r.homEquiv.injective
  rw [homEquiv_comp_restrictedChartHom, chartDifference_app]
  change a.app _ ⟨(adj.homEquiv V (U ⊗ U)).symm m ≫ fst U U⟩ /
      a.app _ ⟨(adj.homEquiv V (U ⊗ U)).symm m ≫ snd U U⟩ =
    h ((fst C C ≫ f) / (snd C C ≫ f))
  rw [hfst, hsnd, map_div]
  dsimp only [h]
  rw [representedGroupHom_apply, representedGroupHom_apply,
    homEquiv_comp_restrictedChartHom, homEquiv_comp_restrictedChartHom]

/-- The restricted difference and the scheme difference have the same underlying image. -/
theorem range_restrictedChartHom_difference {U : Over S}
    (a : (schemeYoneda S).obj U ⟶ G ⋙ forget GrpCat) :
    Set.range (restrictedChartHom t r (chartDifference a)).left =
      Set.range (fieldChartDifference (representedGroup t r) (restrictedChartHom t r a)).left := by
  let m := Functor.LaxMonoidal.μ (Over.pullback t) U U
  have : IsIso m.left := (Over.forget (Spec (.of K))).map_isIso m
  have hm : Function.Surjective m.left := m.left.homeomorph.surjective
  rw [← restrictedChartHom_difference t r a, Over.comp_left]
  change _ = Set.range ((restrictedChartHom t r (chartDifference a)).left ∘ m.left)
  rw [hm.range_comp]

end Langlands.AlgebraicGeometry.AlgebraicSpace

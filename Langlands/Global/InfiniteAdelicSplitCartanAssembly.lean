import Langlands.Global.InfiniteAdelicSplitCartanStatement
import Langlands.Global.InfiniteAdelicParabolicElement
import Langlands.Global.InfiniteAdelicComplexTangentCoordinates
import Langlands.Algebra.HarishChandra.SplitCartanProduct
import Langlands.Algebra.HarishChandra.SplitCartanEquivalence
import Langlands.GroupScheme.RelativeLevi.MaximalTori
import Langlands.GroupScheme.RelativeLevi.ParabolicMaximalTori

/-! # Split Cartan subalgebras from the complexified places -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct LieAlgebra.Pi
open scoped Langlands.GroupScheme.Lie.FieldLie

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme InfiniteAdelicGroupPoints Langlands.Algebra.ComplexLieExtension
  Langlands.Algebra.HarishChandra

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The split Cartan property for the differentials of maximal tori at each complexified
place implies the split Cartan and spectral assertions at the archimedean adeles. -/
theorem infiniteAdelicSplitCartan_of_placeRanges
    (hPlace : ∀ (F : Type u) [Field F] [NumberField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
      (j : T.toGrp ⟶ G), IsConnectedReductive G → IsMaximalTorus j →
      ∀ v : ArchimedeanGL.ComplexifiedPlace F,
        IsSplitCartan (complexifiedPlaceLieMap F j v).range) :
    InfiniteAdelicSplitCartanStatement.{u} := by
  intro F _ _ G Q M V _ _ _ _ q iV l T t hG hq hV hl ht d hsmooth Ainf
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom Q.X.hom := hl.isAffineHom
  let : Smooth M.X.hom := hl.isConnectedReductive.smooth
  obtain ⟨R, r, hr, hmul⟩ := hl.exists_unipotentRadical
  let : IsIso (subgroupMultiplication l r) := hmul
  let j := t ≫ l ≫ q
  have hj : IsMaximalTorus j := by
    dsimp only [j]
    rw [← Category.assoc]
    exact (ht.comp_of_radical_complement l r hl.isClosedSubgroup hr.1).comp_parabolic q hq hG
  let : IsClosedImmersion j.hom.hom.left := hj.2.1
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom j.hom.hom.left
  let : IsAffineHom T.toGrp.X.hom := isAffineHom_of_isAffine _
  let : Smooth T.toGrp.X.hom := ht.1.smooth
  obtain ⟨eT, hsmoothT⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    T.toGrp.X.hom ht.1.smooth ht.1.connectedSpace
  let := smoothChartedSpace F T.toGrp hsmoothT
  let := smoothLieGroup F T.toGrp hsmoothT
  let : LieGroup 𝓘(ℝ, smoothModel F eT) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F T.toGrp) := LieGroup.of_le (n := ∞) (by simp)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  let e : L ≃ₗ⁅ℂ⁆ (∀ v : ArchimedeanGL.ComplexifiedPlace F, ComplexifiedPlaceLie F G v) :=
    { complexifiedTangentCoordinates F hsmooth with
      map_lie' := fun {x y} => funext fun v => complexifiedTangentCoordinates_lie F hsmooth v x y }
  let H := (extendLieHom (pointTangentLieHom F hsmoothT hsmooth j)).range
  let Hplace (v : ArchimedeanGL.ComplexifiedPlace F) := (complexifiedPlaceLieMap F j v).range
  have hcoord : H.toSubmodule.map e.toLinearEquiv.toLinearMap =
      (LieSubalgebra.pi Hplace).toSubmodule :=
    map_range_complexifiedTangentCoordinates F hsmooth hsmoothT j
  have hback : (LieSubalgebra.pi Hplace).map e.symm.toLieHom = H := by
    apply LieSubalgebra.toSubmodule_injective
    change (LieSubalgebra.pi Hplace).toSubmodule.map e.symm.toLinearEquiv.toLinearMap = _
    exact (Submodule.map_symm_eq_iff e.toLinearEquiv).2 hcoord
  have hsplit : IsSplitCartan H :=
    hback ▸ (IsSplitCartan.pi Hplace (hPlace F G T j hG hj)).map e.symm
  have hspan := range_extendLieHom_pointTangent F hsmoothT hsmooth j
  refine ⟨H, hspan, hsplit, ?_⟩
  obtain ⟨X, hX, hInt, hKer, hPos⟩ :=
    exists_archimedeanParabolicElement F q iV l t hG hq hV hl ht hsmooth
  refine ⟨X, ?_, hInt, hKer, hPos⟩
  change X ∈ LinearMap.range (extendLieHom (pointTangentLieHom F hsmoothT hsmooth j)).toLinearMap
  rw [hspan]
  exact hX

end Langlands.Global

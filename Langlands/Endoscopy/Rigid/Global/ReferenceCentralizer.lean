import Langlands.Endoscopy.Rigid.InnerTwist
import Langlands.Endoscopy.Rigid.RealStrongConstant
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.PointCentralizer
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Geometric centralizers of rational reference points -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison
open _root_.CategoryTheory.CartesianMonoidalCategory Opposite
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (x : rationalPoints G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)

/-- A section regarded as a Galois-fixed point over an extension. -/
def sectionPoint : RationalPoint K G :=
  ⟨GaloisPoint.extend F K G (rationalCoeffEquiv F G x),
    fun σ => GaloisPoint.conjugate_extend F K G σ _⟩

theorem sectionPoint_val : (sectionPoint K x).val =
    toUnit ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) ≫ x :=
  (ConstantCentral.toUnit_comp_eq_extend K G x).symm

theorem sectionPoint_map {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) :
    (sectionPoint K (rationalPoints.map f x)).val =
      G.affinePointsTarget f (CommAlgCat.of F K) (sectionPoint K x).val := by
  rw [sectionPoint_val, sectionPoint_val, rationalPoints.map_apply, affinePointsTarget_apply,
    Category.assoc]

theorem mem_sectionPoint_centralizer (g : G.affinePoints (CommAlgCat.of F K)) :
    g ∈ Rigid.pointCentralizer (sectionPoint K x).val ↔
      g ∈ (G.pointCentralizer x).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) := by
  rw [GroupScheme.mem_pointCentralizer, Rigid.pointCentralizer, Subgroup.mem_centralizer_iff,
    sectionPoint_val]
  exact ⟨fun h => (h _ rfl).symm, fun h _ he => by rw [Set.mem_singleton_iff.mp he]; exact h.symm⟩

/-- A centralizer bound on algebraically closed points implies the bound
on schemes. In characteristic zero the closed centralizer is reduced. -/
theorem centralizer_le_of_sectionPoint [CharZero F] [IsAlgClosed K]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hi : IsClosedSubgroup i)
    (h : Rigid.pointCentralizer (sectionPoint K x).val ≤ pointSubgroup K i) :
    G.pointCentralizer x ≤ SubgroupFunctor.range i := by
  obtain ⟨C, j, hj, hcl⟩ := G.pointCentralizer_isClosedRepresentable x
  have : IsClosedImmersion j.hom.hom.left := hcl
  have : IsAffineHom C.X.hom := by
    have h' : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h'
  have : LocallyOfFiniteType C.X.hom := by
    have h' : LocallyOfFiniteType (j.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h'
  have : Smooth C.X.hom := affineCartierSmooth F C inferInstance inferInstance
  have : IsReduced C.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ C.X.hom
  rw [← hj.2]
  refine SplitExistence.range_le_of_extPoints K hi fun t => ?_
  have ht : t ≫ j.hom.hom ∈ (G.pointCentralizer x).carrier (SplitExistence.extPoint K) := by
    rw [← hj.2]
    exact ⟨t, rfl⟩
  exact h ((mem_sectionPoint_centralizer K x _).mpr ht)

/-- For a commutative subgroup the bound gives equality over every field extension. -/
theorem sectionPoint_centralizer_eq (h : G.pointCentralizer x ≤ SubgroupFunctor.range i) :
    Rigid.pointCentralizer (sectionPoint K x).val = pointSubgroup K i := by
  ext g
  rw [mem_sectionPoint_centralizer, ← G.range_eq_pointCentralizer x h]
  rfl

end Langlands.Endoscopy.Rigid.Global

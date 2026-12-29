import Langlands.Endoscopy.Weighted.FrameCoverShift
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange

/-! # The nested covering Levis inside one ambient cover -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.FrameLeviCover
open GroupScheme RationalLie DiagramLeviCoverProof

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {G M H : GroupScheme (Spec (CommRingCat.of F))}
  {r : H ⟶ M} {m : M ⟶ G} (B : FrameLeviCover (r ≫ m))

/-- The preimage of the larger Levi in the same simply connected cover,
with the actual inclusion of the smaller preimage. -/
structure Outer where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  a : A.toGrp ⟶ G
  split : IsSplitSubtorus a
  levi : (torusCentralizer a).IsRepresentedBy m
  P : GroupScheme (Spec (CommRingCat.of F))
  red : IsConnectedReductive P
  j : P ⟶ B.C
  f : P ⟶ M
  square : LeviPreimage (B.π ≫ B.d) m j f
  t : B.P ⟶ P
  through : t ≫ j = B.j
  above : LeviPreimage f r t B.f

theorem exists_outer {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : A.toGrp ⟶ G} (ha : IsSplitSubtorus a) (hm : (torusCentralizer a).IsRepresentedBy m) :
    Nonempty B.Outer := by
  obtain ⟨P, j, f, hP, h⟩ := exists_of_cover ha hm B.cover
  have hl : SubgroupFunctor.range B.j ≤ (SubgroupFunctor.range m).comap (B.π ≫ B.d) := by
    rw [B.square.represents.2]
    exact SubgroupFunctor.comap_mono (SubgroupFunctor.range_comp_le _ _)
  let t := h.represents.factorHom B.j hl
  have ht : t ≫ j = B.j := h.represents.factorHom_comp _ _
  have hr : (SubgroupFunctor.range (r ≫ m)).IsRepresentedBy (r ≫ m) := ⟨B.square.mono, rfl⟩
  have hs := hm.comap_of_comp hr r rfl
  have hu := h.represents.comap_of_comp B.square.represents t ht
  rw [← SubgroupFunctor.comap_comp, h.commutes, SubgroupFunctor.comap_comp, ← hs.2] at hu
  refine ⟨⟨A, a, ha, hm, P, hP, j, f, h, t, ht, hs.1, hu, ?_⟩⟩
  apply hm.hom_ext
  rw [Category.assoc, ← h.commutes, ← Category.assoc, ht, B.square.commutes, Category.assoc]

namespace Outer
variable {B} (D : B.Outer)

def cover : FrameLeviCover m where
  A := D.A
  a := D.a
  split := D.split
  levi := D.levi
  D := B.D
  C := B.C
  d := B.d
  π := B.π
  cover := B.cover
  P := D.P
  red := D.red
  j := D.j
  f := D.f
  square := D.square

instance affine : IsAffineHom D.P.X.hom := D.red.isAffineHom
instance smooth : Smooth D.P.X.hom := D.red.smooth

variable [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
  {x : Space H} (S : B.Shift x)

/-- One central term for both Levis, using their common ambient group. -/
def lift : D.cover.Shift (Lie.targetMapLinear r F x) where
  z := Lie.targetMapLinear r F S.z
  w := Lie.targetMapLinear D.t F S.w
  central := by
    rw [← targetMapLinear_comp]
    exact S.central
  image := by
    change Lie.targetMapLinear D.f F (Lie.targetMapLinear D.t F S.w) + _ = _
    rw [← targetMapLinear_comp, D.above.commutes, targetMapLinear_comp, ← map_add, S.image]

theorem shift (u : Space B.P) :
    (D.lift S).shift (Lie.targetMapLinear D.t F u) = Lie.targetMapLinear r F (S.shift u) := by
  change Lie.targetMapLinear D.f F (Lie.targetMapLinear D.t F u) +
    Lie.targetMapLinear r F S.z = _
  rw [← targetMapLinear_comp, D.above.commutes, targetMapLinear_comp, Shift.shift, map_add]

end Outer
end Langlands.Endoscopy.Weighted.FrameLeviCover

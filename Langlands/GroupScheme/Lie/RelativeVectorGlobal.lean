import Langlands.GroupScheme.Lie.RelativeVectorAffine
import Langlands.GroupScheme.Lie.RelativeVectorBaseChange

/-! # Relative Lie schemes and their affine charts -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.Lie

variable {S : Scheme.{u}} {R : CommRingCat.{u}} {G : GroupScheme S}

local instance relativeVectorGlobalAffineHom (b : Spec R ⟶ S) [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom b)
  infer_instance

/-- An affine chart realizes each kernel point over the chart as its
projection to the original group on the thickened test. -/
def IsRelativeVectorPullChart [IsAffineHom G.X.hom] (V : RelativeVector G)
    (b : Spec R ⟶ S) (e : vectorScheme ((GroupScheme.baseChange b).obj G) ≅
      (Over.pullback b).obj V.X) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A]
    (x : Additive (lieKernel ((GroupScheme.baseChange b).obj G) A)),
    affineThickeningMap A ≫
      (V.points _ (((Over.mapPullbackAdj b).homEquiv _ V.X).symm
        (vectorPoints _ A x ≫ e.hom))).val.left =
      x.toMul.val.left ≫ pullback.fst G.X.hom b

/-- Relative Lie schemes exist for affine group schemes, including smooth affine
ones. Every affine test of the base gives a unique equivariant chart compatible
with the absolute kernel, the affine model and the pullback comparison. -/
def RelativeVectorStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [IsAffineHom G.X.hom],
    Nonempty (RelativeVector G) ∧
    ∀ (V : RelativeVector G) {R : CommRingCat.{u}} (b : Spec R ⟶ S),
      let H := (GroupScheme.baseChange b).obj G
      ∃ e : vectorScheme H ≅ (Over.pullback b).obj V.X,
        IsRelativeVectorPullChart V b e ∧
        (∀ e', IsRelativeVectorPullChart V b e' → e' = e) ∧
        (∀ a : SchemeAction H (vectorScheme H), RepresentsAdjoint H a →
          PullEquivariant b V.adjointAction a e) ∧
        ∀ (W : RelativeVector H) (c : vectorScheme H ≅ W.X)
          (d : W.X ≅ (Over.pullback b).obj V.X),
          IsRelativeVectorChart W c → IsRelativeVectorBaseChange b V W d → c ≪≫ d = e

end Langlands.GroupScheme.Lie

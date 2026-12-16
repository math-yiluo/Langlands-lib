import Langlands.GroupScheme.Lie.VectorAction
import Langlands.GroupScheme.Lie.VectorMap
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.CategoryTheory.MonoidalActionMap

/-! # Base change of affine Lie schemes and their actions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Lie

/-- Pullback of a left action along a base morphism. -/
@[instance_reducible] def pullAction {S T : Scheme.{u}} (b : T ⟶ S) {G : GroupScheme S} {X : Over S}
    (a : SchemeAction G X) :
    SchemeAction ((GroupScheme.baseChange b).obj G) ((Over.pullback b).obj X) :=
  letI : ModObj G.X X := a
  Langlands.MonoidalActionMap.mappedModObj (Over.pullback b) G.X X

/-- Equivariance of the map from a scheme over the new base to a pullback,
tested on every scheme over that base. -/
def PullEquivariant {S T : Scheme.{u}} (b : T ⟶ S) {G : GroupScheme S} {X : Over S}
    {Y : Over T} (a : SchemeAction G X) (a' : SchemeAction ((GroupScheme.baseChange b).obj G) Y)
    (e : Y ≅ (Over.pullback b).obj X) : Prop :=
  ∀ (Z : Over T) (g : Z ⟶ ((GroupScheme.baseChange b).obj G).X) (x : Z ⟶ Y),
    a'.act g x ≫ e.hom = (pullAction b a).act g (x ≫ e.hom)

variable (k K : Type u) [CommRing k] [CommRing K] [Algebra k K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

local instance vectorBaseChangeAffineHom :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- The first projection of the comparison on points must be the actual
linear identification of dual-number kernels over a tower. -/
def IsVectorBaseChange (e : vectorScheme G_K ≅ (Over.pullback (algebraBaseMap k K)).obj
    (vectorScheme G)) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
    (x : Additive (lieKernel G_K A)),
    (vectorPoints G_K A x).left ≫ e.hom.left ≫
      pullback.fst (vectorScheme G).hom (algebraBaseMap k K) =
      (vectorPoints G A (kernelBaseChangeLinearEquiv k K G A x)).left

/-- The canonical comparison under arbitrary ring extension, including scaling
and equivariance for the pulled-back adjoint action. -/
def VectorBaseChangeStatement : Prop :=
  ∀ (k K : Type u) [CommRing k] [CommRing K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom],
    let b := algebraBaseMap k K
    let H := (GroupScheme.baseChange b).obj G
    ∃ e : vectorScheme H ≅ (Over.pullback b).obj (vectorScheme G),
      IsVectorBaseChange k K G e ∧
      (∀ e', IsVectorBaseChange k K G e' → e' = e) ∧
      (∀ c : k, vectorScale H (algebraMap k K c) ≫ e.hom =
        e.hom ≫ (Over.pullback b).map (vectorScale G c)) ∧
      ∀ (a : VectorActions G) (a' : VectorActions H),
        PullEquivariant b a.adjointAction a'.adjointAction e

end Langlands.GroupScheme.Lie

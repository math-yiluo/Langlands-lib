import Langlands.Ngo.Support.RelativeCap
import Langlands.GroupScheme.Lie.VectorBaseChange
import WeilConjectures.TraceFormula.Basic

/-! # The product and action squares on a rational fibre -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Support

/-- Regard the first projection from the fibre at `r` as a morphism over the field. -/
def actionFiberInclusion {K : Type u} [Field K] {S : Over (Spec (.of K))}
    (r : point K ⟶ S) (Y : Over S.left) :
    (Over.pullback r.left).obj Y ⟶ (Over.map S.hom).obj Y :=
  Over.homMk (Limits.pullback.fst Y.hom r.left) (by
    change Limits.pullback.fst Y.hom r.left ≫ Y.hom ≫ S.hom = Limits.pullback.snd Y.hom r.left
    rw [← Category.assoc, Limits.pullback.condition, Category.assoc, Over.w r]
    exact Category.comp_id _)

/-- The two Cartesian squares over the base and the two fibre squares
are compatible with restriction of the pulled-back group action. -/
def ActionFiberDiagramStatement : Prop :=
  ∀ (K : Type u) [Field K] (S : Over (Spec (.of K))) (G : GroupScheme S.left)
    (Y W : Over S.left) (a : SchemeAction G Y) (p : W ⟶ G.X) (q : W ⟶ Y),
    IsPullback p.left q.left G.X.hom Y.hom →
    let F := Over.map S.hom
    let g := relativeStructure S G.X
    let f := relativeStructure S Y
    let m := F.map (a.act p q)
    IsPullback (F.map p) (F.map q) g f ∧ IsPullback (F.map p) m g f ∧
    ∀ r : point K ⟶ S,
      let P := (Over.pullback r.left).obj G.X
      let M := (Over.pullback r.left).obj Y
      let h := actionFiberInclusion r G.X
      let t := actionFiberInclusion r Y
      IsPullback h (toPoint P) g r ∧ IsPullback t (toPoint M) f r ∧
      ∀ (B : GroupScheme (Spec (.of K))) (l : B ⟶ (GroupScheme.baseChange r.left).obj G)
        (T : Over (Spec (.of K))) (u : T ⟶ B.X) (x : T ⟶ M) (z : T ⟶ F.obj W),
        z ≫ F.map p = u ≫ l.hom.hom ≫ h → z ≫ F.map q = x ≫ t →
        z ≫ m = ((Lie.pullAction r.left a).restrict l).act u x ≫ t

end Langlands.Ngo.Support

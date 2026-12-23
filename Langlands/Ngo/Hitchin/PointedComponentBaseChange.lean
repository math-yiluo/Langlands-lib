import Langlands.Ngo.Hitchin.PointedMonodromy
import Langlands.Ngo.Hitchin.SplitComponent
import Langlands.Ngo.Hitchin.ParameterBaseChange
import Langlands.GroupScheme.Lie.VectorBaseChange

/-! # Realizing the pointed monodromy label on the original split curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.Topology

universe u v w

namespace Langlands.Ngo.Hitchin

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A cartesian comparison of parameters identifies the marked geometric
fibres. Projecting both coordinates of the mark gives a split component
on the original curve with exactly the inertia and stabilizer subgroups
of the pointed label. Its toral coordinate lies over the regular open. -/
def PointedComponentBaseChangeStatement : Prop :=
  ∀ {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B} [Smooth X₀.hom] [Smooth X.hom]
    {A₀ : Over B₀} {A : Over B} {q : X.left ⟶ X₀.left}
    {T₀ C₀ P₀ : Over X₀.left} (π₀ : T₀ ⟶ C₀) (rs₀ : C₀.left.Opens)
    (a₀ : Parameter X₀ C₀ A₀) (a : Parameter X ((Over.pullback q).obj C₀) A)
    {s : A.left ⟶ A₀.left} {t : (family X A).left ⟶ (family X₀ A₀).left},
    ComparesParameters a₀ a (pullback.fst C₀.hom q) s t →
    ∀ {G₀ : GroupScheme X₀.left} (σ₀ : SchemeAction G₀ T₀) (hπ₀ : σ₀.IsInvariant π₀)
      {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
      (F₀ : DeckSections P₀ G₀ φ),
    let rs : ((Over.pullback q).obj C₀).left.Opens := (pullback.fst C₀.hom q) ⁻¹ᵁ rs₀
    let π := (Over.pullback q).map π₀
    let σ := Lie.pullAction q σ₀
    ∀ (l : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left),
      l ≫ (regularInclusion X₀ rs₀ a₀).left = (regularInclusion X rs a).left ≫ s →
    ∀ (x : Over.mk (𝟙 B) ⟶ X) {hπ : σ.IsInvariant π}
      {r : B ⟶ ((Over.pullback q).obj P₀).left}
      {S : FrontierStratification (pointedSpace X rs a π x).left}
      {L : S.Index → Subgroup (SemidirectProduct W D φ) × Subgroup (SemidirectProduct W D φ)},
      IsPointedMonodromy X rs a π x (F₀.pullback q) σ hπ r S L →
    ∀ {k : Type u} [Field k] [IsAlgClosed k]
      (z : Spec (.of k) ⟶ (pointedSpace X rs a π x).left)
      {v₀ : Spec (.of k) ⟶ B₀} (z₀ : Over.mk v₀ ⟶ regularBase X₀ rs₀ a₀),
      z₀.left = z ≫ forgetToRegular X rs a π (fixedMark X x A) ≫ l →
    let a' := (Over.pullback X₀.hom).map z₀ ≫ regularParameter X₀ rs₀ a₀
    let t' := (z ≫ pointedToralLift X rs a π x) ≫ pullback.fst T₀.hom q
    let r' := ((z ≫ (pointedSpace X rs a π x).hom) ≫ r) ≫ pullback.fst P₀.hom q
    let pair := L (S.label (z (IsLocalRing.closedPoint k)))
    Nonempty (SplitComponent X₀ π₀ F₀ σ₀ hπ₀ a' t' r' pair) ∧
      Set.range (t' ≫ π₀.left) ⊆ (rs₀ : Set C₀.left)

end Langlands.Ngo.Hitchin

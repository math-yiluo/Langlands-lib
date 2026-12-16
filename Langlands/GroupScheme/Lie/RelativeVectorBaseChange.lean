import Langlands.GroupScheme.Lie.RelativeVector
import Langlands.GroupScheme.Lie.VectorBaseChange
import Langlands.AbelianScheme.Tate.BaseChangeCoherence

/-! # Relative Lie scheme comparisons and coherence -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.Lie

variable {S U : Scheme.{u}} {G H : GroupScheme S}

/-- A comparison inducing the specified group isomorphism on kernel points. -/
def IsRelativeVectorIso (i : G ≅ H) (V : RelativeVector G) (W : RelativeVector H)
    (e : V.X ≅ W.X) : Prop :=
  ∀ (T : Over S) (x : T ⟶ V.X),
    (W.points T (x ≫ e.hom)).val = (V.points T x).val ≫ i.hom.hom.hom

/-- Projecting a Lie point after base change recovers its underlying map into
`G` on the very same thickening. -/
def IsRelativeVectorBaseChange (b : U ⟶ S) (V : RelativeVector G)
    (W : RelativeVector ((GroupScheme.baseChange b).obj G))
    (e : W.X ≅ (Over.pullback b).obj V.X) : Prop :=
  ∀ (T : Over U) (x : T ⟶ W.X),
    (V.points ((Over.map b).obj T)
      (((Over.mapPullbackAdj b).homEquiv T V.X).symm (x ≫ e.hom))).val.left =
      (W.points T x).val.left ≫ pullback.fst G.X.hom b

/-- Unique comparisons along group isomorphisms and base changes. They
intertwine the adjoint actions and respect identity and composite base changes. -/
def RelativeVectorBaseChangeStatement : Prop :=
  (∀ {S : Scheme.{u}} {G H : GroupScheme S} (i : G ≅ H) (V : RelativeVector G)
      (W : RelativeVector H), ∃ e : V.X ≅ W.X,
    IsRelativeVectorIso i V W e ∧
    (∀ e', IsRelativeVectorIso i V W e' → e' = e) ∧
    ∀ (T : Over S) (g : T ⟶ G.X) (x : T ⟶ V.X),
      V.adjointAction.act g x ≫ e.hom = W.adjointAction.act (g ≫ i.hom.hom.hom) (x ≫ e.hom)) ∧
  (∀ {S U : Scheme.{u}} {G : GroupScheme S} (b : U ⟶ S) (V : RelativeVector G),
    Nonempty (RelativeVector ((GroupScheme.baseChange b).obj G)) ∧
    ∀ W : RelativeVector ((GroupScheme.baseChange b).obj G),
      ∃ e : W.X ≅ (Over.pullback b).obj V.X,
        IsRelativeVectorBaseChange b V W e ∧
        (∀ e', IsRelativeVectorBaseChange b V W e' → e' = e) ∧
        PullEquivariant b V.adjointAction W.adjointAction e) ∧
  (∀ {S : Scheme.{u}} {G : GroupScheme S} (V : RelativeVector G)
      (W : RelativeVector ((GroupScheme.baseChange (𝟙 S)).obj G))
      (e : W.X ≅ (Over.pullback (𝟙 S)).obj V.X) (d : W.X ≅ V.X),
    IsRelativeVectorBaseChange (𝟙 S) V W e →
    IsRelativeVectorIso (GroupScheme.baseChangeIdIso G) W V d →
    e ≪≫ Over.pullbackId.app V.X = d) ∧
  ∀ {S U Z : Scheme.{u}} {G : GroupScheme S} (b : U ⟶ S) (c : Z ⟶ U)
    (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange b).obj G))
    (D : RelativeVector ((GroupScheme.baseChange (c ≫ b)).obj G))
    (I : RelativeVector ((GroupScheme.baseChange c).obj ((GroupScheme.baseChange b).obj G)))
    (e : W.X ≅ (Over.pullback b).obj V.X) (f : I.X ≅ (Over.pullback c).obj W.X)
    (h : D.X ≅ (Over.pullback (c ≫ b)).obj V.X) (d : D.X ≅ I.X),
    IsRelativeVectorBaseChange b V W e → IsRelativeVectorBaseChange c W I f →
    IsRelativeVectorBaseChange (c ≫ b) V D h →
    IsRelativeVectorIso (GroupScheme.baseChangeCompIso b c G) D I d →
    h ≪≫ (Over.pullbackComp c b).app V.X = d ≪≫ f ≪≫ (Over.pullback c).mapIso e

end Langlands.GroupScheme.Lie

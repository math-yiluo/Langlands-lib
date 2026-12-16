import Langlands.GroupScheme.TorsorTwistPullback
import Langlands.GroupScheme.TorsorChangeGroup
import Langlands.GroupScheme.Descent.Data

/-! # Sections of associated bundles under iterated pullback -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

open TwistBaseChange

variable {S T U : Scheme.{u}} {G : GroupScheme S} {a : T ⟶ S}

/-- A section of a bundle with fibre `V` associated to a torsor over a test scheme. -/
abbrev SectionMap (P : FppfTorsor ((baseChange a).obj G)) (V : Over S) [ModObj G.X V] :=
  letI := TwistBaseChange.action a G V
  P.EquivariantMap ((Over.pullback a).obj V)

namespace SectionMap

local instance pulledAction {Y : Over S} [ModObj G.X Y] :
    ModObj ((baseChange a).obj G).X ((Over.pullback a).obj Y) :=
  TwistBaseChange.action a G Y

variable {P : FppfTorsor ((baseChange a).obj G)} {V : Over S} [ModObj G.X V]
  (s : P.SectionMap V)

/-- Evaluate the section on a point of the torsor, over the original base. -/
def value {W : Over T} (p : W ⟶ P.X) : (Over.map a).obj W ⟶ V :=
  point a V W (p ≫ s.hom)

/-- The underlying map from the torsor scheme to the original fibre scheme. -/
def projection : P.X.left ⟶ V.left := s.hom.left ≫ pullback.fst V.hom a

theorem value_left {W : Over T} (p : W ⟶ P.X) :
    (value s p).left = p.left ≫ s.hom.left ≫ pullback.fst V.hom a := by
  change (p.left ≫ s.hom.left) ≫ pullback.fst V.hom a = _
  rw [Category.assoc]

theorem value_smul {W : Over T} (g : W ⟶ ((baseChange a).obj G).X) (p : W ⟶ P.X) :
    value s (g • p) = point a G.X W g • value s p := by
  unfold value
  rw [s.equivariant]
  exact point_smul a G V _ _

theorem value_comp {W W' : Over T} (t : W' ⟶ W) (p : W ⟶ P.X) :
    value s (t ≫ p) = (Over.map a).map t ≫ value s p := by
  apply Over.OverMorphism.ext
  change (value s (t ≫ p)).left = t.left ≫ (value s p).left
  rw [value_left, value_left, Over.comp_left, Category.assoc]

def transport {Q : FppfTorsor ((baseChange a).obj G)} (e : Q ⟶ P) :
    Q.SectionMap V := by
  refine ⟨e.iso.hom ≫ s.hom, ?_⟩
  intro W g p
  rw [← Category.assoc, e.equivariant, s.equivariant, Category.assoc]

theorem value_transport {Q : FppfTorsor ((baseChange a).obj G)} (e : Q ⟶ P)
    {W : Over T} (p : W ⟶ Q.X) :
    value (transport s e) p = value s (p ≫ e.iso.hom) := by
  unfold value
  rw [Category.assoc]
  rfl

theorem projection_transport {Q : FppfTorsor ((baseChange a).obj G)} (e : Q ⟶ P) :
    projection (transport s e) = e.iso.hom.left ≫ projection s :=
  Category.assoc _ _ _

variable (b : U ⟶ T) (c : U ⟶ S) (h : b ≫ a = c)

/-- The identity on a test scheme over two equal composites. -/
def reindex (W : Over U) :
    (Over.map c).obj W ⟶ (Over.map a).obj ((Over.map b).obj W) :=
  Over.homMk (𝟙 _) (by
    change 𝟙 W.left ≫ (W.hom ≫ b) ≫ a = W.hom ≫ c
    rw [Category.id_comp, Category.assoc, h])

private theorem reindex_group {W : Over U} (g : W ⟶ ((baseChange c).obj G).X) :
    reindex b c h W ≫ point a G.X _ (point b _ W
      (g ≫ (Descent.pullbackComparison a b c h G).inv.hom.hom)) = point c G.X W g := by
  apply Over.OverMorphism.ext
  change 𝟙 W.left ≫ ((g.left ≫ (Descent.pullbackComparison a b c h G).inv.hom.hom.left) ≫
    pullback.fst _ b) ≫ pullback.fst _ a = g.left ≫ pullback.fst _ c
  refine (Category.id_comp _).trans ((Category.assoc _ _ _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun z => g.left ≫ z) (Descent.pullbackComparison_inv_fst a b c h G)

include h in
private theorem pullHom_w :
    (pullback.fst P.X.hom b ≫ s.hom.left ≫ pullback.fst V.hom a) ≫ V.hom =
      pullback.snd P.X.hom b ≫ c := by
  have hw : s.hom.left ≫ pullback.snd V.hom a = P.X.hom := Over.w s.hom
  have he : (s.hom.left ≫ pullback.fst V.hom a) ≫ V.hom = P.X.hom ≫ a :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => s.hom.left ≫ z)
      (pullback.condition (f := V.hom) (g := a))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hw)))
  rw [Category.assoc, he, ← Category.assoc, pullback.condition, Category.assoc, h]

/-- The pulled-back section as a morphism into the single pullback over `c`. -/
def pullHom (h : b ≫ a = c) : (P.pullback b).X ⟶ (Over.pullback c).obj V :=
  Over.homMk (pullback.lift
    (pullback.fst P.X.hom b ≫ s.hom.left ≫ pullback.fst V.hom a)
    (pullback.snd P.X.hom b) (pullHom_w s b c h))
    (pullback.lift_snd _ _ _)

private theorem point_pullHom {W : Over U} (p : W ⟶ (P.pullback b).X) :
    point c V W (p ≫ pullHom s b c h) =
      reindex b c h W ≫ value s (point b P.X W p) := by
  apply Over.OverMorphism.ext
  change (p.left ≫ (pullHom s b c h).left) ≫ pullback.fst V.hom c =
    𝟙 W.left ≫ (value s (point b P.X W p)).left
  have hf : (pullHom s b c h).left ≫ pullback.fst V.hom c =
      pullback.fst P.X.hom b ≫ s.hom.left ≫ pullback.fst V.hom a := pullback.lift_fst _ _ _
  rw [Category.assoc, hf, Category.id_comp, value_left]
  exact (Category.assoc _ _ _).symm

private theorem point_pullback_smul {W : Over U}
    (g : W ⟶ ((baseChange b).obj ((baseChange a).obj G)).X) (p : W ⟶ (P.pullback b).X) :
    point b P.X W (g • p) =
      point b ((baseChange a).obj G).X W g • point b P.X W p :=
  point_smul b ((baseChange a).obj G) P.X _ _

private theorem pullHom_smul {W : Over U} (g : W ⟶ ((baseChange c).obj G).X)
    (p : W ⟶ (P.pullback b).X) :
    ((g ≫ (Descent.pullbackComparison a b c h G).inv.hom.hom) • p) ≫ pullHom s b c h =
      g • (p ≫ pullHom s b c h) := by
  apply (point c V W).injective
  rw [point_pullHom, point_smul c G V, point_pullHom, point_pullback_smul, value_smul,
    ModObj.comp_smul]
  exact congrArg (fun z => z • (reindex b c h W ≫ value s (point b P.X W p)))
    (reindex_group b c h g)

/-- Pull back an associated section and use the comparison with the specified group. -/
def pull :
    ((P.pullback b).changeGroup (Descent.pullbackComparison a b c h G)).SectionMap V := by
  letI := TwistBaseChange.action c G V
  refine ⟨pullHom s b c h, ?_⟩
  intro W g p
  rw [changeGroup_smul]
  exact pullHom_smul s b c h g p

theorem value_pull {W : Over U} (p : W ⟶ (P.pullback b).X) :
    value (pull s b c h) p = reindex b c h W ≫ value s (point b P.X W p) :=
  point_pullHom s b c h p

theorem projection_pull :
    projection (pull s b c h) = pullback.fst P.X.hom b ≫ projection s :=
  pullback.lift_fst _ _ _

end SectionMap

end Langlands.GroupScheme.FppfTorsor

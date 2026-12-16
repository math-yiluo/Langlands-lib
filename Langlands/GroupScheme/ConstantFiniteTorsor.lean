import Langlands.GroupScheme.ConstantFiniteBaseChange
import Langlands.GroupScheme.FppfTorsor

/-! # The coproduct criterion for torsors under constant finite groups -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.MonoidalActionMap

namespace Langlands.GroupScheme

namespace ConstantFinite.Action

variable {S X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {f : X ⟶ S}
    (A : Action G f) [Flat f] [LocallyOfFinitePresentation f] [Surjective f]

/-- A surjective fppf projection whose translated graphs form a coproduct is a torsor. -/
def torsor (h : A.GraphCoproduct) : FppfTorsor (group S G) where
  X := Over.mk f
  action := A.modObj
  flat := inferInstanceAs (Flat f)
  lfp := inferInstanceAs (LocallyOfFinitePresentation f)
  surjective := inferInstanceAs (Surjective f)
  isIso_leftSMul := A.isIso_leftSMul h

lemma torsor_X (h : A.GraphCoproduct) : (A.torsor h).X = Over.mk f := rfl

lemma torsor_hom (h : A.GraphCoproduct) : (A.torsor h).X.hom = f := rfl

lemma torsor_action (h : A.GraphCoproduct) : (A.torsor h).action = A.modObj := rfl

end ConstantFinite.Action

open ConstantFinite

/-- Constant finite étale groups, base change and the graph criterion for fppf torsors. -/
def ConstantFiniteTorsorStatement : Prop :=
  ∀ (S : Scheme.{u}) (G : Type v) [Group G] [Finite G],
    IsFinite (group S G).X.hom ∧ Etale (group S G).X.hom ∧
    (∀ g : G, sectionHom S g ≫ (group S G).X.hom = 𝟙 S) ∧
    Nonempty (IsColimit (Cofan.mk (group S G).X.left (sectionHom S (G := G)))) ∧
    (∀ Y : Over S, point Y (1 : G) = (1 : Y ⟶ (group S G).X) ∧
      (∀ g h : G, (point Y g : Y ⟶ (group S G).X) * point Y h = point Y (g * h)) ∧
      (∀ g : G, (point Y g : Y ⟶ (group S G).X)⁻¹ = point Y g⁻¹)) ∧
    (∀ (T : Scheme.{u}) (b : T ⟶ S) (Y : Over S) (g : G),
      point ((Over.pullback b).obj Y) g ≫ (groupIso b G).hom.hom.hom =
        (Over.pullback b).map (point Y g)) ∧
    ∀ (X : Scheme.{u}) (f : X ⟶ S) (A : ConstantFinite.Action G f),
      letI := A.modObj
      (∀ g : G, (component (Over.mk f) g).left ≫ (γ[(group S G).X, Over.mk f]).left = A.a g) ∧
      (∀ (T : Scheme.{u}) (b : T ⟶ S),
        letI := (A.pullbackAction b).modObj
        letI := mappedModObj (Over.pullback b) (group S G).X (Over.mk f)
        γ[(group T G).X, Over.mk (pullback.snd f b)] =
          (groupIso b G).hom.hom.hom ▷ (Over.pullback b).obj (Over.mk f) ≫
            γ[(Over.pullback b).obj (group S G).X, (Over.pullback b).obj (Over.mk f)]) ∧
      (∀ [Flat f] [LocallyOfFinitePresentation f] [Surjective f], A.GraphCoproduct →
        ∃ (P : FppfTorsor (group S G)) (e : P.X = Over.mk f),
          (e ▸ P.action : ModObj (group S G).X (Over.mk f)) = A.modObj)

end Langlands.GroupScheme

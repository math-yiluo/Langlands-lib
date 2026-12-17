import Langlands.Ngo.Hitchin.Bun
import Langlands.GroupScheme.TorsorClassifyingStackProof
import Langlands.CategoryTheory.Sites.StackTransport
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Effective descent for bundles on the curve family -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) (G : GroupScheme X.left)

/-- Bundles on `S ×_B X` as a pseudofunctor on the big site of `B`. -/
abbrev bunStack : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
  Langlands.CategoryTheory.StackPullback.reindex (Over.pullback X.hom)
    (FppfTorsor.classifying G)

instance bunStack_isGroupoid (S : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((bunStack X G).obj S) :=
  FppfTorsor.classifying_isGroupoid G (.mk (op (family X S.as.unop)))

/-- Lift the morphism universe in the bundle groupoid to the one for stack charts. -/
def bunStackEquivalence (S : Over B) : Bun X G S ≌ (bunStack X G).obj (.mk (op S)) :=
  ULiftHom.equiv

/-- Restriction on representatives uses the actual map of curve families. -/
def Bun.restrict {S T : Over B} (f : S ⟶ T) : Bun X G T ⥤ Bun X G S :=
  FppfTorsor.reindex G ((Over.pullback X.hom).map f)

theorem bunStack_map_obj {S T : Over B} (f : S ⟶ T) (P : Bun X G T) :
    ((bunStack X G).map f.op.toLoc).toFunctor.obj ((bunStackEquivalence X G T).functor.obj P) =
      (bunStackEquivalence X G S).functor.obj ((Bun.restrict X G f).obj P) := rfl

/-- Effective fppf descent on families follows by transporting descent for
scheme torsors along base change to the curve. -/
theorem bunStack_isStack [IsAffineHom G.X.hom] :
    (bunStack X G).IsStack (Scheme.fppfTopology.over B) := by
  let := FppfTorsor.classifyingStackStatement G
  exact Langlands.CategoryTheory.StackPullback.isStack_reindex
    (Over.pullback X.hom) (FppfTorsor.classifying G) _ _
    (Scheme.fppfTopology.coverPreserving_overPullback X.hom)

end Langlands.Ngo.Hitchin

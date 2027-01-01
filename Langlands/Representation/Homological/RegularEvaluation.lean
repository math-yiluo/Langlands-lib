import Langlands.Representation.Homological.RegularExt
import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Inversion and evaluation for smooth regular duality -/

noncomputable section
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped MonoidAlgebra
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.GroupAction
universe u v

namespace Langlands.SmoothRep

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- View a smooth dual vector as a left intertwiner. -/
abbrev regularHomVal (X : SmoothRep.{0,u,max u v} ℂ G)
    (f : (regularHom.{u,v} G).obj (op X)) : X.representation.IntertwiningMap leftTests :=
  f.val

/-- Evaluation followed by inversion, before restricting its image to smooth vectors. -/
def regularEvaluationMap (X : SmoothRep.{0,u,max u v} ℂ G) :
    X.representation.IntertwiningMap (regularHomAction ((regularHom.{u,v} G).obj (op X))) where
  toLinearMap := {
    toFun x := {
      toLinearMap := {
        toFun f := inversionTests (regularHomVal X f x)
        map_add' f h := map_add inversionTests (regularHomVal X f x) (regularHomVal X h x)
        map_smul' c f := map_smul inversionTests c (regularHomVal X f x) }
      isIntertwining' g := LinearMap.ext fun f => inversionTests_rightTests g (regularHomVal X f x) }
    map_add' x y := Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
      change inversionTests (regularHomVal X f (x + y)) =
        inversionTests (regularHomVal X f x) + inversionTests (regularHomVal X f y)
      rw [map_add, map_add])
    map_smul' c x := Representation.IntertwiningMap.ext (LinearMap.ext fun f => by
      change inversionTests (regularHomVal X f (c • x)) = c • inversionTests (regularHomVal X f x)
      rw [map_smul, map_smul]) }
  isIntertwining' g := LinearMap.ext fun x => Representation.IntertwiningMap.ext
    (LinearMap.ext fun f => by
      change inversionTests (regularHomVal X f (X.representation g x)) =
        rightTests g (inversionTests (regularHomVal X f x))
      rw [(regularHomVal X f).isIntertwining, inversionTests_leftTests])

variable (G)

/-- The natural map to the smooth double dual. -/
def regularEvaluation : 𝟭 _ ⟶ (regularHom.{u,v} G).rightOp ⋙ (regularHom.{u,v} G) where
  app X := ofHom (smoothLift X.isSmooth (regularEvaluationMap X))
  naturality _ _ _ := by rfl

theorem regularEvaluation_triangle (X : SmoothRep.{0,u,max u v} ℂ G) :
    (regularEvaluation G).app ((regularHom.{u,v} G).obj (op X)) ≫
      (regularHom.{u,v} G).map ((regularEvaluation G).app X).op =
      𝟙 ((regularHom.{u,v} G).obj (op X)) := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext ?_
  apply LinearMap.ext
  intro (t : smoothVectors (V := X.representation.IntertwiningMap leftTests) (regularHomAction X))
  apply Subtype.ext
  refine Representation.IntertwiningMap.ext ?_
  exact LinearMap.ext fun x => inversionTests_inversionTests (t.val x)

/-- The transpose adjunction on the whole smooth category. -/
def regularHomAdjunction : (regularHom.{u,v} G).rightOp ⊣ (regularHom.{u,v} G) :=
  Adjunction.mkOfUnitCounit {
    unit := regularEvaluation G
    counit := {
      app X := ((regularEvaluation G).app X.unop).op
      naturality _ _ _ := by rfl }
    left_triangle := by
      apply NatTrans.ext
      funext X
      apply Quiver.Hom.unop_inj
      exact regularEvaluation_triangle.{u,v} G X
    right_triangle := by
      apply NatTrans.ext
      funext X
      exact regularEvaluation_triangle.{u,v} G X.unop }

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Degree zero recovers smooth Hom, naturally in the input. -/
def regularExtZeroIso : regularExt.{u,v} G 0 ≅ (regularHom.{u,v} G) := by
  letI : Limits.PreservesLimits (regularHom.{u,v} G) :=
    (regularHomAdjunction G).rightAdjoint_preservesLimits
  exact (regularHom.{u,v} G).rightDerivedZeroIsoSelf

/-- Bernstein's duality on finitely generated projectives, with the specified
inversion evaluation as the double-dual map. -/
def RegularProjectiveDualityStatement : Prop :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (X : SmoothRep.{0,u,max u v} ℂ H), Projective X → Module.Finite ℂ[H] X.representation.asModule →
    let Y := (regularHom.{u,v} H).obj (op X)
    Projective Y ∧ Module.Finite ℂ[H] Y.representation.asModule ∧
      IsIso ((regularEvaluation H).app X)

end Langlands.SmoothRep

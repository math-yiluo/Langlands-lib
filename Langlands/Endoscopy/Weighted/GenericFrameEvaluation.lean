import Langlands.Ngo.Hitchin.RegularFrameAction
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Langlands.GroupScheme.CocharacterTransport

/-! # Evaluation of the centralizer in one Higgs frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {W : Over (family X S).left}

local notation "H" => CommGroupScheme.toGrp (centralizer X J a)
local notation "A" => familyGroup X G S

private def inFrame (r : W ⟶ P.pair.bundle.X) (T : Over W.left) :
    (T ⟶ ((baseChange W.hom).obj H).X) →* (T ⟶ ((baseChange W.hom).obj A).X) :=
  (baseChangePointsEquiv W.hom A T).symm.toMonoidHom.comp
    ((P.evaluate E (testProjection W T ≫ r)).comp (baseChangePointsEquiv W.hom H T).toMonoidHom)

private theorem inFrame_spec (r : W ⟶ P.pair.bundle.X) (T : Over W.left)
    (z : T ⟶ ((baseChange W.hom).obj H).X) :
    baseChangePointsEquiv W.hom A T (P.inFrame E r T z) =
      P.evaluate E (testProjection W T ≫ r) (baseChangePointsEquiv W.hom H T z) :=
  MulEquiv.apply_symm_apply _ _

private theorem inFrame_natural (r : W ⟶ P.pair.bundle.X) {T T' : Over W.left}
    (q : T' ⟶ T) (z : T ⟶ ((baseChange W.hom).obj H).X) :
    P.inFrame E r T' (q ≫ z) = q ≫ P.inFrame E r T z := by
  apply (baseChangePointsEquiv W.hom A T').injective
  rw [baseChangePointsEquiv_naturality, P.inFrame_spec, P.inFrame_spec,
    baseChangePointsEquiv_naturality, P.evaluate_naturality, ← Category.assoc,
    testProjection_natural]

/-- Centralizer evaluation as a homomorphism of group schemes over a framed test. -/
def frameEvaluation (r : W ⟶ P.pair.bundle.X) :
    (baseChange W.hom).obj H ⟶ (baseChange W.hom).obj A :=
  homOfPoints (P.inFrame E r) (P.inFrame_natural E r)

theorem frameEvaluation_spec (r : W ⟶ P.pair.bundle.X) (T : Over W.left)
    (z : T ⟶ ((baseChange W.hom).obj H).X) :
    baseChangePointsEquiv W.hom A T (z ≫ (P.frameEvaluation E r).hom.hom) =
      P.evaluate E (testProjection W T ≫ r) (baseChangePointsEquiv W.hom H T z) := by
  rw [frameEvaluation, comp_homOfPoints, P.inFrame_spec]

/-- At a section over the test itself, the first projection is the evaluated point. -/
theorem frameEvaluation_fst {D : Scheme.{u}} {x : D ⟶ (family X S).left}
    (r : Over.mk x ⟶ P.pair.bundle.X) (z : Over.mk (𝟙 D) ⟶ ((baseChange x).obj H).X) :
    z.left ≫ (P.frameEvaluation E r).hom.hom.left ≫ pullback.fst (A).X.hom x =
      (P.evaluate E r (baseChangeBasePointsEquiv x H z)).left := by
  let T := Over.mk (𝟙 D)
  let p := testProjection (Over.mk x) T
  have hj : baseChangePointsEquiv x H T z = p ≫ baseChangeBasePointsEquiv x H z := by
    ext1
    rw [baseChangePointsEquiv_left, Over.comp_left, baseChangeBasePointsEquiv_left]
    exact (Category.id_comp _).symm
  have he := P.frameEvaluation_spec E r T z
  rw [show baseChangePointsEquiv (Over.mk x).hom H T z = _ from hj, ← P.evaluate_naturality] at he
  have he' := congrArg Over.Hom.left he
  rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc, Over.comp_left] at he'
  exact he'.trans (Category.id_comp _)

variable {E} {U : V.left.Opens} (he : E.IsRegularOn U)

include he in
theorem evaluate_injective_of_regular (r : W ⟶ P.pair.bundle.X)
    (hr : Set.range (P.fieldAt r).left ⊆ U) : Function.Injective (P.evaluate E r) := by
  intro j j' e
  have h' := congrArg (baseChangePointsEquiv (family X S).hom G W) e
  rw [P.evaluate_spec, P.evaluate_spec] at h'
  exact (baseChangePointsEquiv a.left J.toGrp W).injective
    (he.injective hr _ (P.parameterAt_eq r) h')

include he in
theorem frameEvaluation_mono (r : W ⟶ P.pair.bundle.X)
    (hr : Set.range (P.fieldAt r).left ⊆ U) : Mono (P.frameEvaluation E r).hom.hom := by
  constructor
  intro T j j' e
  have h' := congrArg (baseChangePointsEquiv W.hom A T) e
  rw [P.frameEvaluation_spec, P.frameEvaluation_spec] at h'
  apply (baseChangePointsEquiv W.hom H T).injective
  refine P.evaluate_injective_of_regular he _ ?_ h'
  rw [← P.fieldAt_natural, Over.comp_left]
  rintro _ ⟨t, rfl⟩
  exact hr ⟨_, rfl⟩

include he in
/-- In a regular frame over a field a toric centralizer embeds as a closed subgroup. -/
theorem frameEvaluation_closed [IsAffineHom J.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {L : Type u} [Field L]
    (x : Spec (CommRingCat.of L) ⟶ (family X S).left)
    (r : Over.mk x ⟶ P.pair.bundle.X) (hr : Set.range (P.fieldAt r).left ⊆ U)
    (ht : IsTorus ((baseChange x).obj H)) : IsClosedSubgroup (P.frameEvaluation E r) := by
  have : Mono (P.frameEvaluation E r).hom.hom := P.frameEvaluation_mono he r hr
  have : IsAffineHom ((baseChange x).obj H).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ x
      (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
  have : IsAffineHom ((baseChange x).obj A).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ x
      (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X S).hom inferInstance)
  have : LocallyOfFiniteType ((baseChange x).obj A).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (pullback.snd G.X.hom (family X S).hom) x))
  exact ht.isClosedSubgroup_of_mono (G := (baseChange x).obj A) (P.frameEvaluation E r)

end Langlands.Ngo.Hitchin.HiggsFiber

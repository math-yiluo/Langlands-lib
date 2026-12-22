import Langlands.Ngo.Hitchin.HiggsFrameTranslation
import Langlands.Ngo.Hitchin.RegularStabilizer

/-! # Simple transitivity on frames from regular evaluation -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open DiscProduct
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} (P : HiggsFiber X a χ h)
  {W : Over (family X S).left} {U : V.left.Opens} (he : E.IsRegularOn U)

include he in
/-- Equal fields in a regular orbit determine a unique translating element of
`J_a`. The auxiliary action uses the inverse of the evaluated element. -/
theorem existsUnique_translate (p q : W ⟶ P.pair.bundle.X)
    (hp : Set.range (P.fieldAt p).left ⊆ U) (e : p ≫ P.liftField = q ≫ P.liftField) :
    ∃! j : W ⟶ (centralizer X J a).X, (P.action E).act j p = q := by
  obtain ⟨g, hg, hu⟩ := P.pair.bundle.simplyTransitive p q
  have hfix : SchemeAction.act (H := G) b (baseChangePointsEquiv (family X S).hom G W g)
      (P.fieldAt p) = P.fieldAt p := by
    rw [← P.fieldAt_smul, hg]
    unfold fieldAt
    rw [← P.liftField_fac, ← Category.assoc, ← e, Category.assoc]
  obtain ⟨j, hj, hj'⟩ := he _ hp _ (P.parameterAt_eq p) _ hfix
  let u := baseChangePointsEquiv a.left J.toGrp W
  let v := baseChangePointsEquiv (family X S).hom G W
  have ev : P.evaluate E p (u.symm j) = g := by
    apply v.injective
    refine (P.evaluate_spec E p _).trans ?_
    exact (congrArg (E.eval _ _ (P.parameterAt_eq p)) (u.apply_symm_apply j)).trans hj
  refine ⟨(u.symm j)⁻¹, ?_, ?_⟩
  · change (P.action E).act (u.symm j)⁻¹ p = q
    rw [P.action_apply, translate, inv_inv, ev, hg]
  · intro l hl
    rw [P.action_apply, translate] at hl
    have el : u l⁻¹ = j := hj' _ ((P.evaluate_spec E p l⁻¹).symm.trans (congrArg v (hu _ hl)))
    exact inv_eq_iff_eq_inv.mp (u.injective (el.trans (u.apply_symm_apply _).symm))

variable {D : Scheme.{u}} {i : D ⟶ (family X S).left} {rs : C.left.Opens}
  (hu : χ.left ⁻¹ᵁ rs ≤ U) (hi : Set.range (i ≫ a.left) ⊆ rs)

include he hu hi in
/-- On a base where all fields of the given characteristic are regular,
the band identification gives simple transitivity on the restricted bundle. -/
theorem regularOver_of_band : P.RegularOver E i := by
  intro T p q e
  let u := point i P.pair.bundle.X T
  have hreg : Set.range (P.fieldAt (u p)).left ⊆ U := by
    rintro _ ⟨x, rfl⟩
    apply hu
    change χ.left ((P.fieldAt (u p)).left x) ∈ rs
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← P.parameterAt_eq]
    exact hi ⟨T.hom x, rfl⟩
  have e' := congrArg (point i (fieldSpace a χ h) T) e
  change point i _ T (p ≫ (Over.pullback i).map P.liftField) =
    point i _ T (q ≫ (Over.pullback i).map P.liftField) at e'
  rw [point_map, point_map] at e'
  have htrans := P.existsUnique_translate he (u p) (u q) hreg e'
  let _ := P.action E
  apply (Equiv.existsUnique_congr (point i (centralizer X J a).toGrp.X T) _).mpr htrans
  intro j
  exact (u.injective.eq_iff.symm.trans (by
    have hact : u ((P.restrictedAction E i).act j p) =
        (P.action E).act (point i (centralizer X J a).toGrp.X T j) (u p) :=
      point_smul i (centralizer X J a).toGrp P.pair.bundle.X j p
    rw [hact]))

attribute [local instance] TwistBaseChange.action

/-- Regular action on the restricted frame bundle, constructed from the
stabilizer comparison over the regular open of field values. -/
def regularFrameAction (he : E.IsRegularOn U) (hu : χ.left ⁻¹ᵁ rs ≤ U)
    (hi : Set.range (i ≫ a.left) ⊆ rs) :
    RegularAction ((restrictFixed i a h).obj P) ((baseChange i).obj (centralizer X J a).toGrp) :=
  P.regularAction E i (P.regularOver_of_band he hu hi)

end Langlands.Ngo.Hitchin.HiggsFiber

import Langlands.Endoscopy.Weighted.GeometricTruncation

/-! # Equivariant descent of geometric fixed structures to exact cosets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.GeometricCut.Twist
open _root_.CategoryTheory Ngo.Counting FrobeniusCentralizer
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {J G : Type u} [CommGroup J] [Group G] {S : LangSubgroup G}
  {A : FrobeniusCentralizer J} {e : J →* G} {D : S.GeometricCut A e}
  {j : J} (T : D.Twist j) (he : Function.Injective e) {I : Type t} {Λ : Type w}
  (W : (S.cosets A e he T.compat).Truncation j I Λ)

/-- The cut agrees with the integral and truncation tests on exact solutions. -/
def Compatible : Prop := ∀ x, (S.cosets A e he T.compat).Solves j x →
    (D.keep (Subgroup.quotientMapOfLE S.fixed_le x) ↔ W.integral x ∧ W.accepts x)

local notation "P" => S.cosets A e he T.compat
local notation "q" => Subgroup.quotientMapOfLE S.fixed_le

private theorem fixed_coset (a : J) (x : G ⧸ S.fixed) (h : (P).Fix a x) :
    e a • S.frobCoset (q x) = q x := by
  induction x using QuotientGroup.induction_on with
  | _ g => exact congrArg QuotientGroup.mk (((P).fix_mk _ _).mp h)

private theorem unique_coset (a : J) (x : G ⧸ S.integral) (h : e a • S.frobCoset x = x) :
    ∃! y : G ⧸ S.fixed, (P).Fix a y ∧ q y = x := by
  induction x using QuotientGroup.induction_on with
  | _ g => exact S.exact_lift A e he T.compat a g h.symm

variable (h : T.Compatible he W)

include h in
theorem unique_point (y : T.Fixed) :
    ∃! x : W.Point, (P).Fix (y.twist.val.val * j) x.val ∧ q x.val = y.point.val := by
  have hy : e (y.twist.val.val * j) • S.frobCoset y.point.val = y.point.val := by
    rw [map_mul, mul_smul]
    exact congrArg Point.val y.fixed
  have H := T.unique_coset he _ _ hy
  obtain ⟨x, hx, hq⟩ := H.exists
  have hs : (P).Solves j x := ⟨_, y.twist.property, hx⟩
  obtain ⟨hg, ha⟩ := (h x hs).mp (hq.symm ▸ y.point.retained)
  refine ⟨⟨x, hg, hs, ha⟩, ⟨hx, hq⟩, ?_⟩
  intro z hz
  exact Cosets.Truncation.Point.ext (H.unique hz ⟨hx, hq⟩)

/-- The exact lift of a point together with its principal structure arrow. -/
def lift (y : T.Fixed) : W.Point := (T.unique_point he W h y).choose

theorem lift_spec (y : T.Fixed) :
    (P).Fix (y.twist.val.val * j) (T.lift he W h y).val ∧
      q (T.lift he W h y).val = y.point.val :=
  (T.unique_point he W h y).choose_spec.1

theorem lift_injective : Function.Injective (T.lift he W h) := by
  intro y z heq
  have hy := T.lift_spec he W h y
  have hz := T.lift_spec he W h z
  rw [heq] at hy
  exact TwistedPoint.ext (Point.ext (hy.2.symm.trans hz.2))
    (Subtype.ext (Subtype.ext (mul_right_cancel (hy.1.unique hz.1))))

theorem lift_surjective : Function.Surjective (T.lift he W h) := by
  intro x
  obtain ⟨a, ha, hx⟩ := x.solution
  have hk := (h _ x.solution).mpr ⟨x.good, x.inside⟩
  let r : A.Principal := ⟨⟨a, A.principal_le ha⟩, ha⟩
  let z : D.Point := ⟨q x.val, hk⟩
  have hr : r • T.points z = z := by
    apply Point.ext
    change e a • e j • S.frobCoset (q x.val) = q x.val
    rw [smul_smul, ← map_mul]
    exact T.fixed_coset he _ _ hx
  let y : T.Fixed := ⟨z, r, hr⟩
  exact ⟨y, (T.unique_point he W h y).unique (T.lift_spec he W h y) ⟨hx, rfl⟩⟩

theorem lift_smul (a : A.Principal) (y : T.Fixed) :
    T.lift he W h (a • y) = a • T.lift he W h y := by
  apply (T.unique_point he W h (a • y)).unique (T.lift_spec he W h _)
  have hy := T.lift_spec he W h y
  constructor
  · change (P).Fix (a.val.val * y.twist.val.val * (A.frob a.val.val)⁻¹ * j)
      (e a.val.val • (T.lift he W h y).val)
    have ht : a.val.val * y.twist.val.val * (A.frob a.val.val)⁻¹ * j =
        A.boundary a.val.val * (y.twist.val.val * j) := by
      change _ = (a.val.val / A.frob a.val.val) * _
      rw [div_eq_mul_inv, mul_right_comm a.val.val, mul_assoc]
    rw [ht]
    exact ((P).fix_translate _ _ _).mpr hy.1
  · change q (e a.val.val • (T.lift he W h y).val) = e a.val.val • y.point.val
    rw [← hy.2]
    generalize (T.lift he W h y).val = z
    induction z using QuotientGroup.induction_on with
    | _ g => rfl

/-- On principal arrows the lift preserves the group label. -/
def liftFunctor : ActionCategory A.Principal T.Fixed ⥤ ActionCategory A.Principal W.Point where
  obj y := T.lift he W h y.back
  map {y _} f := Functor.Elements.homMk f.hom
    ((T.lift_smul he W h f.hom y.back).symm.trans (congrArg (T.lift he W h) f.map_val))
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

theorem liftFunctor_isEquivalence : (T.liftFunctor he W h).IsEquivalence := by
  let L := T.liftFunctor he W h
  have : L.Faithful := ⟨fun {_ _} _ _ heq =>
    Functor.Elements.hom_ext (congrArg (fun f => f.hom) heq)⟩
  have : L.Full := by
    constructor
    intro y z f
    have ha : (show A.Principal from f.hom) • y.back = z.back :=
      T.lift_injective he W h ((T.lift_smul he W h f.hom y.back).trans f.map_val)
    exact ⟨Functor.Elements.homMk f.hom ha, Functor.Elements.hom_ext rfl⟩
  have : L.EssSurj := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := T.lift_surjective he W h x.back
    refine ⟨(y : ActionCategory A.Principal T.Fixed), ⟨eqToIso ?_⟩⟩
    exact (congrArg (fun z : W.Point => (z : ActionCategory A.Principal W.Point)) hy).trans
      (ActionCategory.back_coe x)
  exact (show L.IsEquivalence from {})

/-- The principal action groupoid of exact truncated cosets computes the
fixed structures on the geometric action groupoid. -/
def fixedEquiv : ActionCategory A.Principal W.Point ≌ Endofunctor.IsoAlgebra T.functor := by
  have := T.liftFunctor_isEquivalence he W h
  exact (T.readEquiv.trans (T.liftFunctor he W h).asEquivalence).symm

/-- The same equivalence with the groupoid written as the fibres of the
orbit table used in the count. -/
def tableEquiv (K : Subgroup J) (hk : K ≤ A.fixed)
    (hcl : (A.principal ⊓ A.fixed ⊔ K).relIndex A.fixed ≠ 0)
    (hu : Nat.card ↥(A.principal ⊓ K) ≠ 0) [Finite A.coinvariantMap.ker]
    (hl : ∀ i, W.level i ≤ K) (hi : ∀ i, (W.level i).relIndex K ≠ 0) [Finite W.Index] :
    (W.table K hk hcl hu hl hi).fibres.C ≌ Endofunctor.IsoAlgebra T.functor :=
  T.fixedEquiv he W h

end Langlands.Endoscopy.Weighted.LangSubgroup.GeometricCut.Twist

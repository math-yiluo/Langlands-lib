import Langlands.GroupScheme.Rational.ChevalleySteinbergSystem
import Langlands.GroupScheme.Rational.AdjacentSimpleRootCommutator
import Langlands.GroupScheme.Rational.MergedRootGaloisData
import Langlands.GroupScheme.Rational.RootFactorPairSymmetry
import Langlands.GroupScheme.Rational.TitsNormalizer
import Langlands.GroupScheme.SplitExistence.WeylWords

/-! # Sign changes of a Chevalley system -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

/-- Two group elements agree up to inversion. -/
def EqOrInv {H : Type*} [Group H] (a b : H) : Prop := a = b ∨ a = b⁻¹

namespace EqOrInv

variable {H H' : Type*} [Group H] [Group H'] {a b c : H}

@[refl] theorem refl (a : H) : EqOrInv a a := Or.inl rfl

@[symm] theorem symm (h : EqOrInv a b) : EqOrInv b a := by
  rcases h with rfl | rfl
  · exact refl _
  · exact Or.inr (inv_inv _).symm

theorem trans (h : EqOrInv a b) (h' : EqOrInv b c) : EqOrInv a c := by
  rcases h with rfl | rfl
  · exact h'
  · rcases h' with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (inv_inv _)

theorem map {F : Type*} [FunLike F H H'] [MonoidHomClass F H H']
    (h : EqOrInv a b) (f : F) : EqOrInv (f a) (f b) := by
  rcases h with rfl | rfl
  · exact refl _
  · exact Or.inr (map_inv f _)

end EqOrInv

namespace SplitPinning

variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G}

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono

namespace RootParametrization

variable {α : p.rootIndex} (x y : p.RootParametrization α)

theorem unitPoint_scale_neg_one : (x.scale (-1)).unitPoint = x.unitPoint⁻¹ := by
  change (x.scale (-1)).rationalPoint 1 = (x.rationalPoint 1)⁻¹
  rw [scale_rationalPoint, Units.val_neg, Units.val_one, mul_one, rationalPoint_neg]

/-- An opposite pair around a coordinate-one point computes its reflection point. -/
theorem reflectionRepresentative_point_of_pair {q : rationalPoints G × rationalPoints G}
    (hq : RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root α) x.unitPoint q) :
    x.reflectionRepresentative.point = q.1 * x.unitPoint * q.2 := by
  rw [x.eq_oppositeFactorPair hq, reflectionRepresentative_point]

/-- Inverting the coordinate-one point inverts its normalizing reflection point. -/
theorem reflectionRepresentative_point_eq_inv (h : y.unitPoint = x.unitPoint⁻¹) :
    y.reflectionRepresentative.point = x.reflectionRepresentative.point⁻¹ := by
  have hq := x.oppositeFactorPair_spec.inv p.inclusion
  rw [← h] at hq
  rw [y.reflectionRepresentative_point_of_pair hq, x.reflectionRepresentative_point,
    h, mul_inv_rev, mul_inv_rev, mul_assoc]

/-- The reflection point depends on the coordinate-one point up to the same inversion. -/
theorem reflectionRepresentative_eqOrInv (h : EqOrInv y.unitPoint x.unitPoint) :
    EqOrInv y.reflectionRepresentative.point x.reflectionRepresentative.point := by
  rcases h with h | h
  · left
    have hq := x.oppositeFactorPair_spec
    rw [← h] at hq
    rw [y.reflectionRepresentative_point_of_pair hq, x.reflectionRepresentative_point, h]
  · exact Or.inr (x.reflectionRepresentative_point_eq_inv y h)

/-- Conjugating a root point by a normalizer conjugates its canonical reflection point. -/
theorem reflectionRepresentative_point_conj {β : p.rootIndex}
    (y : p.RootParametrization β) (n : normalizerPoints p.inclusion)
    (hroot : weylAction p.inclusion n (p.rootDatum.root α) = p.rootDatum.root β)
    (hpoint : MulAut.conj (n : rationalPoints G) x.unitPoint = y.unitPoint) :
    MulAut.conj (n : rationalPoints G) x.reflectionRepresentative.point =
      y.reflectionRepresentative.point := by
  let f := MulAut.conj (n : rationalPoints G)
  let q := x.oppositeFactorPair
  have hq := x.oppositeFactorPair_spec
  have hneg : weylAction p.inclusion n (-p.rootDatum.root α) = -p.rootDatum.root β := by
    exact ((weylAction p.inclusion n).map_neg _).trans (congrArg Neg.neg hroot)
  have hmem {z : rationalPoints G}
      (hz : z ∈ (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root α)).carrier
        (Over.mk (𝟙 _))) :
      f z ∈ (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root β)).carrier
        (Over.mk (𝟙 _)) := by
    have hz' := RelativeRoot.normalizer_conj_mem p.inclusion _ n hz
    simpa only [GroupScheme.constantPoint_self, hneg, f, MulAut.conj_apply] using hz'
  have ht : f q.1 * y.unitPoint * f q.2 ∈ normalizerPoints p.inclusion := by
    rw [← show f x.unitPoint = y.unitPoint from hpoint, ← map_mul, ← map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ n.property hq.2.2)
      (Subgroup.inv_mem _ n.property)
  have hpair : RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root β) y.unitPoint
      (f q.1, f q.2) := ⟨hmem hq.1, hmem hq.2.1, ht⟩
  change f x.reflectionRepresentative.point = _
  rw [y.reflectionRepresentative_point_of_pair hpair, x.reflectionRepresentative_point,
    map_mul, map_mul, show f x.unitPoint = y.unitPoint from hpoint]

/-- Conjugation of the coordinate-one point up to inversion transports the lift up to inversion. -/
theorem reflectionRepresentative_conj_eqOrInv {β : p.rootIndex}
    (y : p.RootParametrization β) (n : normalizerPoints p.inclusion)
    (hroot : weylAction p.inclusion n (p.rootDatum.root α) = p.rootDatum.root β)
    (hpoint : EqOrInv (MulAut.conj (n : rationalPoints G) x.unitPoint) y.unitPoint) :
    EqOrInv (MulAut.conj (n : rationalPoints G) x.reflectionRepresentative.point)
      y.reflectionRepresentative.point := by
  rcases hpoint with h | h
  · exact Or.inl (x.reflectionRepresentative_point_conj y n hroot h)
  · rw [← y.unitPoint_scale_neg_one] at h
    rw [x.reflectionRepresentative_point_conj (y.scale (-1)) n hroot h]
    exact Or.inr (y.reflectionRepresentative_point_eq_inv _ y.unitPoint_scale_neg_one)

end RootParametrization

/-- A named reflection conjugates coordinate-one points up to inversion in a Chevalley system. -/
theorem IsChevalleySystem.conj_reflection {x : ∀ α, p.RootParametrization α}
    (hx : p.IsChevalleySystem x) (α β : p.rootIndex) :
    EqOrInv (MulAut.conj (x α).reflectionRepresentative.point (x β).unitPoint)
      (x (p.rootDatum.reflectionPerm α β)).unitPoint :=
  hx.2 α β _ (p.rootDatum.root_reflectionPerm α β)

private theorem conj_inv_of_conj {H : Type*} [Group H] {n a b : H}
    (h : EqOrInv (MulAut.conj n b) a) : EqOrInv (MulAut.conj n⁻¹ a) b := by
  have h' := (EqOrInv.symm h).map (MulAut.conj n⁻¹)
  simpa only [MulAut.conj_apply, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel,
    inv_mul_cancel, mul_one] using h'

/-- The inverse lift has the same effect on root points up to inversion. -/
theorem IsChevalleySystem.conj_reflection_inv {x : ∀ α, p.RootParametrization α}
    (hx : p.IsChevalleySystem x) (α β : p.rootIndex) :
    EqOrInv (MulAut.conj (x α).reflectionRepresentative.point⁻¹ (x β).unitPoint)
      (x (p.rootDatum.reflectionPerm α β)).unitPoint := by
  apply conj_inv_of_conj
  have h := hx.conj_reflection α (p.rootDatum.reflectionPerm α β)
  rw [p.rootDatum.reflectionPerm_self] at h
  exact h

/-- The canonical pinned simple lifts act up to inversion on every refining Chevalley system. -/
theorem IsChevalleySystem.conj_titsNormalizerPoint {x : ∀ α, p.RootParametrization α}
    (hx : p.IsChevalleySystem x) (m : p.NormalizedSimpleRootParametrizations)
    (hm : ∀ a : p.base.support, EqOrInv (x a).unitPoint (m a).unitPoint)
    (a : p.base.support) (β : p.rootIndex) :
    EqOrInv (MulAut.conj (p.titsNormalizerPoint a : rationalPoints G) (x β).unitPoint)
      (x (p.rootDatum.reflectionPerm a β)).unitPoint := by
  have hn := (x a).reflectionRepresentative_eqOrInv (m a).toRootParametrization (hm a).symm
  unfold titsNormalizerPoint titsReflectionRepresentatives
  rw [p.normalizedSimpleRootParametrizations_eq m]
  change EqOrInv (MulAut.conj (m a).toRootParametrization.reflectionRepresentative.point
    (x β).unitPoint) _
  rcases hn with h | h
  · rw [h]
    exact hx.conj_reflection a β
  · rw [h]
    exact hx.conj_reflection_inv a β

variable (p) in
private def rootIndexEquivRelativeRoots : p.rootIndex ≃ relativeRoots p.inclusion :=
  (Equiv.ofInjective p.rootDatum.root p.rootDatum.root.injective).trans
    (Set.equivOfEq (p.isRootDatum.2.1.trans (relativeRoots_eq_roots p.inclusion).symm))

variable (p) in
/-- The permutation of indexed roots induced by an actual normalizer point. -/
def normalizerRootPerm : normalizerPoints p.inclusion →* Equiv.Perm p.rootIndex where
  toFun n := (p.rootIndexEquivRelativeRoots.trans (weylRootPerm p.inclusion n)).trans
    p.rootIndexEquivRelativeRoots.symm
  map_one' := by
    apply Equiv.ext
    intro α
    apply p.rootIndexEquivRelativeRoots.injective
    apply Subtype.ext
    change (p.rootIndexEquivRelativeRoots
      (p.rootIndexEquivRelativeRoots.symm _)).val = _
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, coe_weylRootPerm,
      Equiv.Perm.one_apply, map_one]
    rfl
  map_mul' n m := by
    apply Equiv.ext
    intro α
    apply p.rootIndexEquivRelativeRoots.injective
    apply Subtype.ext
    change (p.rootIndexEquivRelativeRoots
      (p.rootIndexEquivRelativeRoots.symm _)).val =
      (p.rootIndexEquivRelativeRoots (p.rootIndexEquivRelativeRoots.symm _)).val
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, coe_weylRootPerm, map_mul,
      LinearEquiv.mul_apply]

theorem root_normalizerRootPerm (n : normalizerPoints p.inclusion) (α : p.rootIndex) :
    p.rootDatum.root (p.normalizerRootPerm n α) = weylAction p.inclusion n (p.rootDatum.root α) := by
  change (p.rootIndexEquivRelativeRoots
    (p.rootIndexEquivRelativeRoots.symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem normalizerRootPerm_titsNormalizerPoint (a : p.base.support) (β : p.rootIndex) :
    p.normalizerRootPerm (p.titsNormalizerPoint a) β = p.rootDatum.reflectionPerm a β := by
  apply p.rootDatum.root.injective
  rw [root_normalizerRootPerm, p.weylAction_titsNormalizerPoint, p.rootDatum.root_reflectionPerm]

/-- Signed conjugation by the pinned lifts extends to the group they generate. -/
theorem conj_rootPoints_of_mem_titsNormalizer {x : ∀ α, p.RootParametrization α}
    (hs : ∀ (a : p.base.support) β,
      EqOrInv (MulAut.conj (p.titsNormalizerPoint a : rationalPoints G) (x β).unitPoint)
        (x (p.rootDatum.reflectionPerm a β)).unitPoint)
    {n : normalizerPoints p.inclusion} (hn : n ∈ p.titsNormalizer) (β : p.rootIndex) :
    EqOrInv (MulAut.conj (n : rationalPoints G) (x β).unitPoint)
      (x (p.normalizerRootPerm n β)).unitPoint := by
  unfold titsNormalizer at hn
  induction hn using Subgroup.closure_induction generalizing β with
  | mem n hn =>
    obtain ⟨a, rfl⟩ := hn
    rw [normalizerRootPerm_titsNormalizerPoint]
    exact hs a β
  | one =>
    rw [map_one, Equiv.Perm.one_apply, Subgroup.coe_one, map_one, MulAut.one_apply]
  | mul n m _ _ hn hm =>
    rw [map_mul, Equiv.Perm.mul_apply, Subgroup.coe_mul, map_mul, MulAut.mul_apply]
    exact ((hm β).map (MulAut.conj (n : rationalPoints G))).trans (hn _)
  | inv n _ hn =>
    apply conj_inv_of_conj
    have h := hn (p.normalizerRootPerm n⁻¹ β)
    rwa [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h

/-- Every root is the image of a simple root under a product of the pinned lifts. -/
theorem exists_titsNormalizer_send_simple (β : p.rootIndex) :
    ∃ (n : normalizerPoints p.inclusion), n ∈ p.titsNormalizer ∧
      ∃ a : p.base.support, p.normalizerRootPerm n a = β := by
  let : p.rootDatum.IsReduced := p.isReduced
  obtain ⟨w, a, ha⟩ := SplitExistence.exists_weylWord_root (b := p.base) β
  have hw (l : List p.base.support) :
      (l.map p.titsNormalizerPoint).prod ∈ p.titsNormalizer ∧
      weylAction p.inclusion (l.map p.titsNormalizerPoint).prod =
        SplitExistence.weylWord p.rootDatum p.base l := by
    induction l with
    | nil =>
      refine ⟨p.titsNormalizer.one_mem, ?_⟩
      rw [List.map_nil, List.prod_nil, map_one]
      rfl
    | cons i l ih =>
      refine ⟨p.titsNormalizer.mul_mem (p.titsNormalizerPoint_mem i) ih.1, ?_⟩
      apply LinearEquiv.ext
      intro χ
      rw [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply,
        p.weylAction_titsNormalizerPoint, ih.2]
      rfl
  refine ⟨_, (hw w).1, a, p.rootDatum.root.injective ?_⟩
  rw [root_normalizerRootPerm, (hw w).2, ha]

/-- A change of sign, implemented by the scalar `-1` when the argument is true. -/
def RootParametrization.changeSign {α : p.rootIndex} (x : p.RootParametrization α)
    (s : Bool) : p.RootParametrization α := if s then x.scale (-1) else x

theorem RootParametrization.changeSign_unitPoint {α : p.rootIndex}
    (x : p.RootParametrization α) (s : Bool) :
    (x.changeSign s).unitPoint = if s then x.unitPoint⁻¹ else x.unitPoint := by
  cases s <;> simp [changeSign, unitPoint_scale_neg_one]

theorem RootParametrization.changeSign_eqOrInv {α : p.rootIndex}
    (x : p.RootParametrization α) (s : Bool) : EqOrInv (x.changeSign s).unitPoint x.unitPoint := by
  rw [x.changeSign_unitPoint]
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Simultaneous sign changes on opposite roots preserve the Chevalley conditions. -/
theorem IsChevalleySystem.changeSign {x : ∀ α, p.RootParametrization α}
    (hx : p.IsChevalleySystem x) (s : p.rootIndex → Bool)
    (hs : ∀ α α', p.rootDatum.root α' = -p.rootDatum.root α → s α' = s α) :
    p.IsChevalleySystem (fun α => (x α).changeSign (s α)) := by
  refine ⟨?_, ?_⟩
  · intro α α' hα'
    have hp := hx.1 α α' hα'
    simp only [RootParametrization.changeSign_unitPoint, hs α α' hα']
    cases h : s α
    · simpa only [Bool.false_eq_true, ite_false] using hp
    · simpa only [ite_true, inv_inv] using hp.inv p.inclusion
  · intro α β β' hβ'
    have he : p.rootDatum.reflectionPerm α β = β' :=
      p.rootDatum.root.injective ((p.rootDatum.root_reflectionPerm _ _).trans hβ'.symm)
    subst β'
    let y := fun α => (x α).changeSign (s α)
    change EqOrInv (MulAut.conj (y α).reflectionRepresentative.point (y β).unitPoint)
      (y (p.rootDatum.reflectionPerm α β)).unitPoint
    have hβ := (x β).changeSign_eqOrInv (s β)
    have htarget := (x (p.rootDatum.reflectionPerm α β)).changeSign_eqOrInv
      (s (p.rootDatum.reflectionPerm α β))
    refine (hβ.map (MulAut.conj (y α).reflectionRepresentative.point)).trans
      (EqOrInv.trans ?_ htarget.symm)
    rcases (x α).reflectionRepresentative_eqOrInv (y α) ((x α).changeSign_eqOrInv (s α))
      with h | h
    · rw [h]
      exact hx.conj_reflection α β
    · rw [h]
      exact hx.conj_reflection_inv α β

end SplitPinning

end Langlands.GroupScheme

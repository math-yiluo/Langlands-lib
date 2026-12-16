import Langlands.Endoscopy.Real.RealEllipticOrbitStatement

/-! # Signed representatives fixed by the last exchange -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m}

namespace SignedOrder

variable (w : SignedOrder m)

def index : Equiv.Perm (Half m) := w.1.optionCongr

/-- Complete the chosen swaps to an even number by the unique choice on the last pair. -/
def flip : Half m → Bool
  | some i => w.2 i
  | none => decide (Odd (Finset.univ.filter (fun i => w.2 i)).card)

/-- Pullback along the signed permutation. -/
def pull : MulAut (Points m) where
  toFun a i := oriented (a (w.index i)) (w.flip i)
  invFun a j := oriented (a (w.index.symm j)) (w.flip (w.index.symm j))
  left_inv a := by
    funext i
    simp only [Equiv.apply_symm_apply]
    cases w.flip (w.index.symm i) <;> simp [oriented]
  right_inv a := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases w.flip i <;> simp [oriented]
  map_mul' a b := by
    funext i
    simp only [Pi.mul_apply]
    cases w.flip i <;> simp [oriented, mul_comm]

def pullCircle (u : CompactElliptic m) : CompactElliptic m := fun i =>
  if w.flip i then (u (w.index i))⁻¹ else u (w.index i)

theorem pull_includeCircle (u : CompactElliptic m) :
    w.pull (includeCircle m u) = includeCircle m (w.pullCircle u) := by
  funext i
  change oriented (Circle.toUnits (u (w.index i))) (w.flip i) = Circle.toUnits _
  unfold pullCircle
  cases w.flip i
  · rfl
  · exact (map_inv Circle.toUnits _).symm

theorem matches_pull (a : Points m) : w.Matches (w.pull a) a := fun _ => rfl

theorem theta_pull (a : Points m) : w.pull (theta m a) = theta m (w.pull a) := by
  funext i
  cases i with
  | some i => rfl
  | none =>
    change oriented (a none)⁻¹ (w.flip none) = (oriented (a none) (w.flip none))⁻¹
    cases w.flip none <;> rfl

def exchange (b : Bool) (x : ℂ × ℂ) : ℂ × ℂ := if b then x.swap else x

def reorder : Pairs m ≃ₗ[ℂ] Pairs m where
  toFun x i := exchange (w.flip (w.index.symm i)) (x (w.index.symm i))
  invFun x i := exchange (w.flip i) (x (w.index i))
  left_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases w.flip i <;> rfl
  right_inv x := by
    funext i
    simp only [Equiv.apply_symm_apply]
    cases w.flip (w.index.symm i) <;> rfl
  map_add' x y := by funext i; simp only [Pi.add_apply]; cases w.flip (w.index.symm i) <;> rfl
  map_smul' c x := by funext i; simp only [Pi.smul_apply]; cases w.flip (w.index.symm i) <;> rfl

theorem reorder_apply (x : Pairs m) (i : Half m) :
    w.reorder x (w.index i) = exchange (w.flip i) (x i) := by
  simp [reorder]

theorem cross_reorder (x y : Pairs m) : cross (w.reorder x) (w.reorder y) = cross x y := by
  unfold cross
  rw [← Equiv.sum_comp w.index]
  apply Finset.sum_congr rfl
  intro i _
  rw [reorder_apply, reorder_apply]
  cases w.flip i
  · rfl
  · exact add_comm _ _

theorem reorder_scale (a : Points m) (x : Pairs m) :
    w.reorder (scale (w.pull a) x) = scale a (w.reorder x) := by
  funext j
  obtain ⟨i, rfl⟩ := w.index.surjective j
  rw [reorder_apply]
  change exchange (w.flip i) (pairScale (oriented (a (w.index i)) (w.flip i)) (x i)) =
    pairScale (a (w.index i)) (w.reorder x (w.index i))
  rw [reorder_apply]
  cases w.flip i <;> simp [oriented, exchange, pairScale]

theorem reorder_lastSwap (x : Pairs m) :
    w.reorder (lastSwap m x) = lastSwap m (w.reorder x) := by
  funext j
  obtain ⟨i, rfl⟩ := w.index.surjective j
  rw [reorder_apply]
  cases i with
  | some i => exact (w.reorder_apply x (some i)).symm
  | none =>
    change exchange (w.flip none) (x none).swap = (w.reorder x (w.index none)).swap
    rw [reorder_apply]
    cases w.flip none <;> rfl

theorem reorder_descent (t : PairSigns m) (x : Pairs m) :
    w.reorder (descent (w.pullSigns t) x) = descent t (w.reorder x) := by
  funext j
  obtain ⟨i, rfl⟩ := w.index.surjective j
  rw [reorder_apply]
  have he : ellipticSigns m (w.pullSigns t) i = ellipticSigns m t (w.index i) := rfl
  simp only [descent, reorder_apply, he]
  cases w.flip i <;> rfl

end SignedOrder

namespace ComplexChart

variable {e : Chart d s} {f : Chart d t} (E : ComplexChart e) (F : ComplexChart f)
    (w : SignedOrder m)

def lift : full m (complexUnit d) :=
  ⟨E.coord.trans (w.reorder.trans E.coord.symm), by
    intro x y
    change EvenOrthogonal.pairing _ _ (E.coord.symm (w.reorder (E.coord x)))
      (E.coord.symm (w.reorder (E.coord y))) = EvenOrthogonal.pairing _ _ x y
    rw [← E.isometry, E.coord.apply_symm_apply, E.coord.apply_symm_apply,
      w.cross_reorder, E.isometry]⟩

theorem lift_apply (x : Space m ℂ) :
    E.coord ((E.lift w).val x) = w.reorder (E.coord x) := E.coord.apply_symm_apply _

theorem lift_rotate (a : Points m) :
    E.lift w * E.rotate (w.pull a) = E.rotate a * E.lift w := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply E.coord.injective
  change E.coord ((E.lift w).val ((E.rotate (w.pull a)).val x)) =
    E.coord ((E.rotate a).val ((E.lift w).val x))
  rw [lift_apply, rotate_apply, rotate_apply, lift_apply, w.reorder_scale]

theorem lift_mirror : Commute (E.lift w) E.mirror := by
  change E.lift w * E.mirror = E.mirror * E.lift w
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply E.coord.injective
  change E.coord ((E.lift w).val (E.mirror.val x)) = E.coord (E.mirror.val ((E.lift w).val x))
  rw [lift_apply, mirror_apply, mirror_apply, lift_apply, w.reorder_lastSwap]

theorem lift_twisted (a : Points m) :
    E.lift w * E.twisted (w.pull a) = E.twisted a * E.lift w := by
  rw [twisted, twisted, ← mul_assoc, lift_rotate, mul_assoc, (E.lift_mirror w).eq, mul_assoc]

/-- Normalizers whose class modulo rotations is fixed by the last exchange. -/
def FixedClass (n : full m (complexUnit d)) : Prop :=
  n ∈ Subgroup.normalizer E.rotate.range ∧ ∃ b, E.mirror * n = n * E.twisted b

theorem fixedClass_lift : E.FixedClass (E.lift w) := by
  refine ⟨?_, 1, ?_⟩
  · intro g
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := w.pull.surjective a
      exact ⟨b, by rw [lift_rotate, mul_inv_cancel_right]⟩
    · rintro ⟨b, hb⟩
      refine ⟨w.pull b, ?_⟩
      apply mul_left_cancel (a := E.lift w)
      rw [lift_rotate, hb, inv_mul_cancel_right]
  · rw [twisted, map_one, one_mul, (E.lift_mirror w).eq]

theorem transition_lift_cocycle :
    E.HasCocycle (E.transition F * E.lift w) (ellipticSigns m (w.pullSigns t / s)) := by
  intro x
  apply F.coord.injective
  change F.coord (star ((E.transition F).val ((E.lift w).val x))) =
    F.coord ((E.transition F).val ((E.lift w).val
      ((E.rotate (ellipticSigns m (w.pullSigns t / s))).val (star x))))
  rw [F.conjugation, transition_apply, transition_apply, lift_apply, lift_apply,
    rotate_apply, E.conjugation, ← w.reorder_descent, descent_relative s (w.pullSigns t)]

theorem transition_lift_twisted (u : CompactElliptic m) :
    E.transition F * E.lift w * E.twisted (includeCircle m (w.pullCircle u)) =
      F.twisted (includeCircle m u) * (E.transition F * E.lift w) := by
  rw [← w.pull_includeCircle, mul_assoc, lift_twisted, ← mul_assoc,
    transition_twisted, mul_assoc]

/-- Changing the lift by a rotation changes the two entries by one coboundary. -/
theorem represents_lift (u : CompactElliptic m) (a : Points m) :
    E.Represents F (E.transition F * (E.lift w * E.rotate a)) u
      (representative m (w.pullSigns t / s, w.pullCircle u) / boundary m a) := by
  rw [← mul_assoc]
  constructor
  · change E.HasCocycle _ (ellipticSigns m (w.pullSigns t / s) / (a / sigma m a))
    rw [div_eq_mul_inv _ (a / sigma m a), inv_div]
    exact E.cocycle_mul (E.transition_lift_cocycle F w) a
  · change E.transition F * E.lift w * E.rotate a *
      E.twisted (includeCircle m (w.pullCircle u) / (a / theta m a)) = _
    rw [mul_assoc, rotate_twisted, ← mul_assoc, transition_lift_twisted, mul_assoc]

theorem class_lift {n : full m (complexUnit d)} (hn : ∃ a, n = E.lift w * E.rotate a)
    (u : CompactElliptic m) :
    ∃! p : cycles m, E.Represents F (E.transition F * n) u p ∧
      classOf m p = comparison m (w.pullSigns t / s, fun i => w.pullCircle u (some i)) := by
  obtain ⟨a, rfl⟩ := hn
  have hp := E.represents_lift F w u a
  refine ⟨_, ⟨hp, ?_⟩, fun _ hq => E.represents_unique F hq.1 hp⟩
  rw [map_div, (classOf_eq_one _).mpr ⟨a, rfl⟩, div_one, class_representative]

open EllipticPairing
open EllipticWeil (normalClass)

/-- The numerator in the pairing convention with inverse parameter cocycle. -/
theorem pairing_lift {n : full m (complexUnit d)} (hn : ∃ a, n = E.lift w * E.rotate a)
    {u : CompactElliptic m} {p : cycles m} (hp : E.Represents F (E.transition F * n) u p)
    {P : Pairing m} (hP : Normalized P) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0) :
    P (normalClass m (frequency r b)⁻¹) (classOf m p) =
      (signLabel m (w.pullSigns t / s) r * ellipticCharacter b (w.pullCircle u))⁻¹ := by
  obtain ⟨q, ⟨hq, he⟩, _⟩ := E.class_lift F w hn u
  have hz : (w.pullSigns t / s)⁻¹ = w.pullSigns t / s :=
    ellipticSigns_injective m (by rw [map_inv, ellipticSigns_inv])
  rw [E.represents_unique F hp hq, he, ← class_representative]
  apply inv_injective
  rw [inv_inv]
  simpa only [opposite, hz] using hP.opposite_eq r (w.pullSigns t / s) b hb (w.pullCircle u)

end ComplexChart

end EllipticPlanes

/-- Fixed Weyl classes have unique signed orders and the explicit representatives are special. -/
def RealEllipticWeylStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s : PairSigns m) (e : Chart d s) (E : ComplexChart e),
    (∀ w : SignedOrder m, E.lift w ∈ special m (complexUnit d)) ∧
    (∀ g : special m (complexUnit d), E.FixedClass g.val →
      ∃! w : SignedOrder m, ∃ a, g.val = E.lift w * E.rotate a)

open EllipticPairing
open EllipticWeil (normalClass)

theorem RealEllipticWeylStatement.evaluate (h : RealEllipticWeylStatement)
    {m : ℕ} {d : ℝˣ} {s t : PairSigns m} {e : Chart d s} {f : Chart d t}
    (E : ComplexChart e) (F : ComplexChart f) (n : special m (complexUnit d))
    (hn : E.FixedClass n.val) (u : CompactElliptic m) {P : Pairing m} (hP : Normalized P) :
    ∃! w : SignedOrder m, (∃ a, n.val = E.lift w * E.rotate a) ∧
      (E.lift w ∈ special m (complexUnit d) ∧ Commute (E.lift w) E.mirror) ∧
      ∃! p : cycles m, E.Represents F (E.transition F * n.val) u p ∧
        ∀ (r : PairSigns m) (b : Half m → ℕ), b none = 0 →
          P (normalClass m (frequency r b)⁻¹) (classOf m p) =
            (signLabel m (w.pullSigns t / s) r * ellipticCharacter b (w.pullCircle u))⁻¹ := by
  obtain ⟨w, hw, huniq⟩ := (h m d s e E).2 n hn
  obtain ⟨p, ⟨hp, _⟩, _⟩ := E.class_lift F w hw u
  exact ⟨w, ⟨hw, ⟨(h m d s e E).1 w, E.lift_mirror w⟩,
    p, ⟨hp, E.pairing_lift F w hw hp hP⟩, fun _ hq => E.represents_unique F hq.1 hp⟩,
    fun _ hv => huniq _ hv.1⟩

end Langlands.Endoscopy.Real

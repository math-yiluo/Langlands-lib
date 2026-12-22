import Langlands.Endoscopy.Weighted.WeylCup
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Semiconj.Basic
import Mathlib.Algebra.Ring.Parity

/-! # Lifting simple reflections using their centralizers -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup

variable {E H I : Type*} [Group E] [Group H]

/-- Involutions over a family of reflections, respecting every conjugacy
between members of the family. -/
structure ReflectionLift (p : E →* H) (a : I → H) where
  s : I → E
  over : ∀ i, p (s i) = a i
  square : ∀ i, s i * s i = 1
  transport : ∀ e i j, SemiconjBy (p e) (a i) (a j) → SemiconjBy e (s i) (s j)

namespace ReflectionLift
variable {p : E →* H} {a : I → H}

/-- Independent choices at each reflection suffice if a lift commutes
with the preimage of its centralizer. -/
theorem exists_of_centralizer (hp : Function.Surjective p)
    (h : ∀ i, ∃ x, p x = a i ∧ x * x = 1 ∧
      ∀ e, SemiconjBy (p e) (a i) (a i) → SemiconjBy e x x) :
    Nonempty (ReflectionLift p a) := by
  classical
  choose x hx hs hc using h
  let q := fun i => ConjClasses.mk (a i)
  let r := fun i => (show q i ∈ Set.range q from ⟨i, rfl⟩).choose
  have hr (i) : q (r i) = q i := (show q i ∈ Set.range q from ⟨i, rfl⟩).choose_spec
  have hr' (i j) (he : q i = q j) : r i = r j := by
    let pick := fun t : Set.range q => t.property.choose
    exact congrArg pick (show (⟨q i, i, rfl⟩ : Set.range q) = ⟨q j, j, rfl⟩ from Subtype.ext he)
  have hg (i) : ∃ e, SemiconjBy (p e) (a (r i)) (a i) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hr i))
    obtain ⟨e, rfl⟩ := hp g
    exact ⟨e, (mul_inv_eq_iff_eq_mul.mp hg)⟩
  choose g hg using hg
  refine ⟨⟨fun i => g i * x (r i) * (g i)⁻¹, ?_, ?_, ?_⟩⟩
  · intro i
    rw [map_mul, map_mul, map_inv, hx, mul_inv_eq_iff_eq_mul]
    exact hg i
  · intro i
    rw [conj_mul, hs, mul_one, mul_inv_cancel]
  · intro e i j hij
    have hij' : r i = r j := hr' i j (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨p e, mul_inv_eq_iff_eq_mul.mpr hij⟩))
    have ht : SemiconjBy (p ((g j)⁻¹ * e * g i)) (a (r i)) (a (r i)) := by
      rw [map_mul, map_mul, map_inv]
      have hj := hg j
      rw [← hij'] at hj
      exact ((SemiconjBy.inv_symm_left_iff.mpr hj).mul_left hij).mul_left (hg i)
    have hl := hc (r i) _ ht
    have hrj := SemiconjBy.conj_mk (g j) (x (r j))
    rw [← hij'] at hrj
    have hm := (hrj.mul_left hl).mul_left
      (SemiconjBy.inv_symm_left_iff.mpr (SemiconjBy.conj_mk (g i) (x (r i))))
    rw [← hij']
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hm

private theorem cancel_word (x y : E) (hx : x * x = 1) (hy : y * y = 1) (n : ℕ) :
    (x * y) ^ n * x * (x * y) ^ n = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rhs; rw [pow_succ']
    rw [pow_succ]
    calc
      _ = (x * y) ^ n * (x * y * x * (x * y)) * (x * y) ^ n := by simp only [mul_assoc]
      _ = _ := by
        rw [mul_assoc (x * y) x, ← mul_assoc x x, hx, one_mul, mul_assoc x y, hy, mul_one, ih]

private theorem even_word (x y : E) (hx : x * x = 1) (hy : y * y = 1) (n : ℕ) :
    SemiconjBy ((x * y) ^ n) x x ↔ (x * y) ^ (2 * n) = 1 := by
  rw [SemiconjBy, ← mul_left_inj (a := (x * y) ^ n), cancel_word x y hx hy, mul_assoc,
    ← pow_add, two_mul]
  exact (eq_comm.trans (mul_eq_left))

private theorem odd_word (x y : E) (hx : x * x = 1) (hy : y * y = 1) (n : ℕ) :
    SemiconjBy ((x * y) ^ n) x y ↔ (x * y) ^ (2 * n + 1) = 1 := by
  rw [SemiconjBy, ← mul_left_inj (a := (x * y) ^ n), cancel_word x y hx hy,
    ← mul_left_inj (a := x * y), ← mul_assoc x x, hx, one_mul, mul_assoc y, mul_assoc y,
    ← pow_add, ← pow_succ, two_mul]
  exact (eq_comm.trans (mul_eq_left))

theorem liftable (R : ReflectionLift p a) (m : CoxeterMatrix I)
    (ha : m.IsLiftable a) : m.IsLiftable R.s := by
  intro i j
  have hii (k) : a k * a k = 1 := by rw [← R.over, ← map_mul, R.square, map_one]
  have h := ha i j
  obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' (m i j)
  · rw [hn] at h ⊢
    apply (even_word _ _ (R.square i) (R.square j) n).mp
    apply R.transport
    rw [map_pow, map_mul, R.over, R.over]
    exact (even_word _ _ (hii i) (hii j) n).mpr h
  · rw [hn] at h ⊢
    apply (odd_word _ _ (R.square i) (R.square j) n).mp
    apply R.transport
    rw [map_pow, map_mul, R.over, R.over]
    exact (odd_word _ _ (hii i) (hii j) n).mpr h

end ReflectionLift

open groupCohomology Extension
variable {M K G : Type*} [CommGroup M] [MulDistribMulAction H M] [Group K] [Group G]
  {f : H × H → M} {hf : IsMulCocycle₂ f} {ρ : K →* H} {j : G →* H} {α : G →* MulAut K}
  {m : CoxeterMatrix I}

instance : Group (Extension hf) where
  inv a := ⟨a.base⁻¹, (f (1, 1))⁻¹ / f (a.base⁻¹, a.base) / (a.base⁻¹ • a.scalar)⟩
  inv_mul_cancel a := by
    apply Extension.ext
    · exact inv_mul_cancel a.base
    · change (f (1, 1))⁻¹ / f (a.base⁻¹, a.base) / (a.base⁻¹ • a.scalar) *
          (a.base⁻¹ • a.scalar) * f (a.base⁻¹, a.base) = (f (1, 1))⁻¹
      rw [div_mul_cancel, div_mul_cancel]

/-- Scalar equations at one reflection for the square and the commutation
with lifts of all elements in its centralizer. -/
def LocalLift (f : H × H → M) (s : H) (a : M) : Prop :=
  a * a * f (s, s) = (f (1, 1))⁻¹ ∧
  ∀ g, g * s = s * g → g • a * f (g, s) = a * f (s, g)

theorem LocalLift.lifts {s : H} {a : M} (ha : LocalLift f s a) (hs : s * s = 1)
    (hM : ∀ b : M, s • b = b) :
    ∃ x, proj hf x = s ∧ x * x = 1 ∧
      ∀ e, SemiconjBy (proj hf e) s s → SemiconjBy e x x := by
  refine ⟨⟨s, a⟩, rfl, ?_, ?_⟩
  · apply Extension.ext
    · exact hs
    · change a * s • a * f (s, s) = (f (1, 1))⁻¹
      rw [hM, ha.1]
  · intro e he
    apply Extension.ext
    · exact he
    · change e.scalar * e.base • a * f (e.base, s) = a * s • e.scalar * f (s, e.base)
      rw [hM, mul_assoc, ha.2 e.base he, mul_comm a e.scalar, mul_assoc]

theorem exists_splitting (hf : IsMulCocycle₂ f) (cs : CoxeterSystem m K)
    (hm : ∀ k (a : M), ρ k • a = a)
    (hp : ∀ g i, ∃ b, α g (cs.simple i) = cs.simple b ∧
      j g * ρ (cs.simple i) = ρ (cs.simple b) * j g)
    (hl : ∀ i, ∃ a, LocalLift f (ρ (cs.simple i)) a) :
    Nonempty (Splitting hf ρ j α) := by
  have h : Nonempty (ReflectionLift (proj hf) (fun i => ρ (cs.simple i))) := by
    refine ReflectionLift.exists_of_centralizer (fun g => ⟨sectionOf hf g, rfl⟩) fun i => ?_
    obtain ⟨a, ha⟩ := hl i
    exact ha.lifts (by rw [← map_mul, cs.simple_mul_simple_self, map_one]) (hm _)
  obtain ⟨R⟩ := h
  have hr : m.IsLiftable (fun i => ρ (cs.simple i)) := by
    intro i k
    rw [← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
  refine ⟨ofSimple cs R.s (R.liftable m hr) R.over fun g i => ?_⟩
  obtain ⟨b, h₁, h₂⟩ := hp g i
  exact ⟨b, h₁, R.transport (sectionOf hf (j g)) i b h₂⟩

end Langlands.Endoscopy.Weighted.WeylCup

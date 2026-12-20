import Langlands.Endoscopy.Real.ProductRealRows
import Langlands.Endoscopy.Real.ProductCommonScales

/-! # Odd dilations of mixed real parameters -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean NumberField

namespace Dilation

variable {n : ℕ}

/-- Raise the complex coordinate to an odd power, keeping `j` fixed. -/
def weil (hn : Odd n) : RealWeil →ₜ* RealWeil where
  toFun w := (w.complexPart ^ n, w.parity)
  map_one' := by change ((1 : ℂˣ) ^ n, false) = ((1, false) : RealWeil); rw [one_pow]
  map_mul' := by
    rintro ⟨z, b⟩ ⟨y, c⟩
    refine RealWeil.ext ?_ rfl
    change (z * (if b then star y else y) * (if b && c then -1 else 1)) ^ n =
      z ^ n * (if b then star (y ^ n) else y ^ n) * (if b && c then -1 else 1)
    cases b <;> cases c <;> simp [mul_pow, star_pow, hn.neg_pow]
  continuous_toFun := (RealWeil.continuous_complexPart.pow n).prodMk RealWeil.continuous_parity

variable (hn : Odd n)

theorem surjective : Function.Surjective (weil hn) := by
  rintro ⟨z, b⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) hn.pos
  have h0 : w ≠ 0 := fun he => z.ne_zero (by rw [← hw, he, zero_pow hn.pos.ne'])
  refine ⟨(Units.mk0 w h0, b), RealWeil.ext ?_ rfl⟩
  apply Units.ext
  change ((Units.mk0 w h0 ^ n : ℂˣ) : ℂ) = _
  rw [Units.val_pow_eq_pow_val]
  exact hw

theorem weil_j : weil hn RealWeil.j = RealWeil.j := by
  change ((1 : ℂˣ) ^ n, true) = ((1, true) : RealWeil)
  rw [one_pow]

variable {m : ℕ}

def rep (ρ : LRep .archimedean RealWeil m) : LRep .archimedean RealWeil m := by
  refine ⟨ρ.val.comp (weil hn).toMonoidHom, fun w => ρ.property.1 (weil hn w),
    ρ.property.2.1.comp (weil hn).continuous, ?_⟩
  intro i j
  refine ⟨MvPolynomial.C ((ρ.val 1).val i j), fun d => ?_⟩
  change (ρ.val (weil hn 1)).val i j = _
  rw [map_one, MvPolynomial.eval_C]

/-- Pullback on simultaneous conjugacy classes of maps from the real Weil group. -/
def pull : LClass .archimedean RealWeil m → LClass .archimedean RealWeil m :=
  Quotient.map (rep hn) (by
    rintro ρ σ ⟨g, h⟩
    exact ⟨g, fun t => h (weil hn t)⟩)

theorem injective : Function.Injective (pull (m := m) hn) := by
  intro x y
  induction x using Quotient.inductionOn with | _ ρ =>
  induction y using Quotient.inductionOn with | _ σ =>
  intro h
  change lClassOf (rep hn ρ) = lClassOf (rep hn σ) at h
  obtain ⟨g, hg⟩ := Quotient.exact h
  refine Quotient.sound ⟨g, fun w => ?_⟩
  obtain ⟨t, rfl⟩ := surjective hn w
  exact hg t

def block (b : Block RealLabels) : Block RealLabels := ⟨b.m, pull hn b.label, b.n⟩

theorem block_injective : Function.Injective (block hn) := by
  rintro ⟨m, x, a⟩ ⟨r, y, b⟩ h
  obtain rfl : m = r := congrArg Block.m h
  obtain rfl : a = b := congrArg Block.n h
  simp only [block, Block.mk.injEq, heq_eq_eq, true_and, and_true] at h
  rw [injective hn h]

theorem model {c : Kind} {k : ℕ} {x : RealLabels c.rank} (h : Model c k x) :
    Model c (n * k) (pull hn x) := by
  cases c with
  | line ε =>
    obtain ⟨ρ, rfl, hz, hj⟩ := h
    refine ⟨rep hn ρ, rfl, fun z => hz (z ^ n), ?_⟩
    change (ρ.val (weil hn RealWeil.j)).val 0 0 = _
    rw [weil_j, hj]
  | orthogonal | symplectic =>
    obtain ⟨ρ, rfl, hz, hj⟩ := h
    refine ⟨rep hn ρ, rfl, fun z => ?_, ?_⟩
    · specialize hz (z ^ n)
      simp only [Units.val_pow_eq_pow_val, norm_pow, Complex.ofReal_pow, ← div_pow,
        ← pow_mul] at hz
      exact hz
    · change (ρ.val (weil hn RealWeil.j)).val = _
      rw [weil_j, hj, pow_mul, hn.neg_one_pow]

theorem realSum_eq (s : Shape) (k : s.I → ℕ) :
    realSum s (fun i => n * k i) = (realSum s k).map (block hn) := by
  unfold realSum assemble
  rw [Multiset.map_map]
  refine congrArg (fun f => Multiset.map f Finset.univ.val) (funext fun i => ?_)
  have he := (model_iff _ _ _).mp (model hn (realRow_model (s.kind i) (k i)))
  simp only [Function.comp_apply, block, realRows, he]

end Dilation

universe u v w
variable {s : Shape} {D : RealData.{w} s} {n : ℕ}

theorem generic_assemble {C : ℕ+ → Type u} (a : Rows s C) : Generic (assemble a) := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hb
  rfl

theorem Kind.Weight.scale {c : Kind} {k : ℕ} (h : c.Weight k) (hn : Odd n) :
    c.Weight (n * k) := by
  cases c with
  | line ε => exact mul_eq_zero_of_right _ h
  | orthogonal => exact ⟨Nat.mul_pos hn.pos h.1, h.2.mul_left n⟩
  | symplectic => exact hn.mul h

/-- All the discrete conditions at an odd scale except for membership in the
marked image follow from discreteness at the original weights. -/
theorem Discrete.scale {x : RealSum} {k : s.I → ℕ} (hx : Discrete D x k) (hn : Odd n)
    (hi : D.inImage (realSum s (fun i => n * k i))) :
    Discrete D (realSum s (fun i => n * k i)) (fun i => n * k i) := by
  have he := (weightModel_iff s k x).mp hx.weightModel
  refine ⟨hx.series, hi, generic_assemble _, ?_, ?_, fun i => (hx.weights i).scale hn,
    realSum_weightModel _ _⟩
  · rw [Dilation.realSum_eq hn, ← he, ← hx.degree_eq]
    unfold degree
    rw [Multiset.map_map]
    rfl
  · rw [Dilation.realSum_eq hn, ← he]
    exact hx.distinct.map (Dilation.block_injective hn)

variable (P : Problem D)

/-- The only remaining real conditions are on the explicit standard sum. -/
theorem Problem.occurs_iff (n : ℕ) : P.Occurs n ↔ Odd n ∧
    D.inImage (realSum s (P.scaled n)) ∧
    D.centre (realSum s (P.scaled n)) = P.auxiliaryCharacter := by
  constructor
  · intro h
    refine ⟨h.odd, ?_⟩
    obtain ⟨x, hx, hc⟩ := h
    rw [← (weightModel_iff _ _ _).mp hx.weightModel]
    exact ⟨hx.image, hc⟩
  · rintro ⟨hn, hi, hc⟩
    obtain ⟨_, hx⟩ := P.base
    exact ⟨_, hx.scale hn hi, hc⟩

/-- The correction at scale one suffices if the explicit image and centre
conditions hold at all sufficiently large odd scales. -/
theorem Problem.common_of_odd {K : Type u} [Field K] [NumberField K]
    {L : Type v} [Field L] [NumberField L] (T : CentralTests s K) (U : CentralTests s L)
    (u₀ : InfinitePlace K) (t : InfinitePlace L) (B : ℕ)
    (h : ∀ n ≥ B, Odd n → D.inImage (realSum s (P.scaled n)) ∧
      D.centre (realSum s (P.scaled n)) = P.auxiliaryCharacter) :
    CommonScales P u₀ (T.corrected P u₀ 1) t (U.corrected P t 1) := by
  apply corrected_common
  intro b
  let q := max B b
  have ho : Odd (1 + jointPeriod T U * q) := by
    refine ⟨T.modulus * U.modulus * q, ?_⟩
    rw [jointPeriod, mul_assoc, add_comm]
  have hq := (le_max_left B b).trans (Nat.le_mul_of_pos_left q (jointPeriod_pos T U))
  exact ⟨q, le_max_right _ _, (P.occurs_iff _).mpr ⟨ho, h _ (by omega) ho⟩⟩

end Langlands.Endoscopy.Real.ProductGlobalization

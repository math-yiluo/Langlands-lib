import Langlands.Endoscopy.LocalDuality.ExponentialCup

/-! # The exponential and its integral periods in cocharacter coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LatticeExponential
open LocalDuality Multiplicative

variable {X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]

abbrev Dual (X : Type) [AddCommGroup X] := Multiplicative X →* ℂˣ
abbrev Forms (X A : Type) [AddCommGroup X] [AddCommGroup A] := Multiplicative (X →+ A)

/-- Pullback on complex dual points. -/
def dualMap (f : X →+ Y) : Dual Y →* Dual X := MonoidHom.compHom' f.toMultiplicative

/-- Pullback on logarithms or integral forms. -/
def formMap (f : X →+ Y) : Forms Y A →* Forms X A :=
  MonoidHom.mk' (fun l => ofAdd (l.toAdd.comp f)) (by intros; rfl)

theorem dualMap_apply (f : X →+ Y) (b : Dual Y) (x : X) :
    dualMap f b (ofAdd x) = b (ofAdd (f x)) := rfl

theorem formMap_apply (f : X →+ Y) (l : Forms Y A) (x : X) :
    (formMap f l).toAdd x = l.toAdd (f x) := rfl

private theorem ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def phase : ℂ →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun z => Additive.ofMul (Units.mk0 (periodExp z) (Complex.exp_ne_zero _))) (by
    intro x y
    apply Additive.toMul.injective
    apply Units.ext
    change periodExp (x + y) = periodExp x * periodExp y
    rw [periodExp, mul_add, Complex.exp_add]
    rfl)

theorem phase_surjective : Function.Surjective phase := by
  intro b
  refine ⟨Complex.log (b.toMul : ℂ) / (2 * Real.pi * Complex.I), ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change periodExp _ = (b.toMul : ℂ)
  rw [periodExp, mul_div_cancel₀ _ ne_zero, Complex.exp_log (Units.ne_zero _)]

/-- Exponentiate a complex additive form with period one. -/
def exp (X : Type) [AddCommGroup X] : Forms X ℂ →* Dual X :=
  MonoidHom.mk' (fun l => (phase.comp l.toAdd).toMultiplicative) (by
    intro a b
    apply MonoidHom.ext
    intro x
    exact congrArg Additive.toMul (map_add phase (a.toAdd x.toAdd) (b.toAdd x.toAdd)))

theorem exp_apply (l : Forms X ℂ) (x : X) :
    (exp X l (ofAdd x) : ℂ) = periodExp (l.toAdd x) := rfl

theorem exp_surjective (X : Type) [AddCommGroup X] [Module.Free ℤ X] :
    Function.Surjective (exp X) := by
  intro b
  obtain ⟨l, hl⟩ := Module.projective_lifting_property phase.toIntLinearMap
    b.toAdditiveRight.toIntLinearMap phase_surjective
  refine ⟨ofAdd l.toAddMonoidHom, MonoidHom.ext fun x => ?_⟩
  exact congrArg Additive.toMul (LinearMap.congr_fun hl x.toAdd)

theorem exp_map (f : X →+ Y) (l : Forms Y ℂ) :
    exp X (formMap f l) = dualMap f (exp Y l) := by
  apply MonoidHom.ext
  intro x
  rfl

private theorem exists_integral (l : (exp X).ker) :
    ∃ z : X →+ ℤ, ∀ x, (z x : ℂ) = l.val.toAdd x := by
  have h (x : X) : ∃ n : ℤ, (n : ℂ) = l.val.toAdd x := by
    have h₁ : periodExp (l.val.toAdd x) = 1 := by
      rw [← exp_apply, MonoidHom.mem_ker.mp l.property, MonoidHom.one_apply, Units.val_one]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h₁
    exact ⟨n, (mul_left_cancel₀ ne_zero (hn.trans (mul_comm _ _))).symm⟩
  choose z hz using h
  refine ⟨AddMonoidHom.mk' z ?_, hz⟩
  intro x y
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add, hz, hz, hz, map_add]

/-- The unique integral form represented by a logarithm of the identity. -/
def period (X : Type) [AddCommGroup X] : (exp X).ker →* Forms X ℤ :=
  MonoidHom.mk' (fun l => ofAdd (exists_integral l).choose) (by
    intro a b
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro x
    change (exists_integral (a * b)).choose x =
      (exists_integral a).choose x + (exists_integral b).choose x
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_add, (exists_integral _).choose_spec, (exists_integral a).choose_spec,
      (exists_integral b).choose_spec]
    rfl)

theorem period_apply (l : (exp X).ker) (x : X) :
    ((period X l).toAdd x : ℂ) = l.val.toAdd x := (exists_integral l).choose_spec x

theorem period_map (f : X →+ Y) (a : (exp X).ker) (b : (exp Y).ker)
    (h : a.val = formMap f b.val) : period X a = formMap f (period Y b) := by
  apply toAdd.injective
  apply AddMonoidHom.ext
  intro x
  apply Int.cast_injective (α := ℂ)
  rw [period_apply, formMap_apply, period_apply, h, formMap_apply]

end Langlands.Endoscopy.Weighted.LatticeExponential

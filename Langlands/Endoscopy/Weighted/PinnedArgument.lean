import Langlands.Endoscopy.Weighted.ResidualLift

/-! # Combining the geometric inversion arguments -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.PinnedArgument

variable {K : Type*} [Field K] [CharZero K] (m : Prop) (z a b l c : K)

/-- Sign of the exponent of the auxiliary lift. -/
def exponent (m : Prop) : ℤ := if m then -1 else 1

theorem odd : Odd (exponent m) := by
  unfold exponent
  split
  · exact ⟨-1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

/-- Scalar of the auxiliary root factor with differential scale `l`. -/
def residual : K :=
  if m then (if z = -1 then -(l * b) else z + 1)
  else (if z = 1 then l * b / a else (z - 1) / a)

/-- Lie splitting argument, using the norm coroot as coordinate. -/
def lie : K :=
  if z = 1 then (if m then b ^ 2 else b) else if m ∧ z = -1 then b else 1

/-- Group splitting argument with the type three change included. -/
def groupArg (m : Prop) (a : K) := if m then a ^ 2 else a

/-- After cancellation only the semisimple value, scale and adjustment
for the squared case remain. -/
def parameter : K :=
  if m then c ^ 2 * (if z = 1 then l ^ 2 / 2 else if z = -1 then -l
    else (z - z⁻¹) ^ 2 / (z + 1))
  else if z = 1 then l else z - 1

/-- Only multipliable roots require a choice for the group denominator. -/
def Adapted : Prop :=
  m → a = c * (if z = 1 ∨ z = -1 then l * b else z - z⁻¹)

omit [CharZero K] in
theorem neg_inv (hz : z ≠ -1) : z⁻¹ ≠ -1 := by
  intro h
  have := congrArg Inv.inv h
  exact hz (by simpa using this)

theorem residual_opp (hz : z ≠ 0) :
    residual m z⁻¹ (-a) (-b) l = residual m z a b l / z := by
  by_cases hp : z = 1
  · subst z
    by_cases hm : m <;> simp [residual,hm,show (1 : K) ≠ -1 by norm_num]
  by_cases hn : z = -1
  · subst z
    by_cases hm : m <;> simp [residual,hm,hp,div_neg]
  by_cases hm : m <;> simp [residual,hm,hn,hp,neg_inv z hn] <;> field_simp <;> ring

theorem Adapted.opp (h : Adapted m z a b l c) : Adapted m z⁻¹ (-a) (-b) l c := by
  intro hm
  rw [h hm]
  by_cases hp : z = 1
  · simp [hp]
  by_cases hn : z = -1
  · simp [hn]
  simp [hp,hn,neg_inv z hn]
  ring

theorem combine (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0) (h : Adapted m z a b l c) :
    groupArg m a * residual m z a b l ^ exponent m / lie m z b = parameter m z l c := by
  by_cases hm : m
  · rw [h hm]
    by_cases hp : z = 1
    · simp [groupArg,residual,exponent,lie,parameter,hm,hp,show (1 : K) ≠ -1 by norm_num]
      field_simp
      ring
    by_cases hn : z = -1
    · simp [groupArg,residual,exponent,lie,parameter,hm,hn,show (-1 : K) ≠ 1 by norm_num]
      field_simp
    simp [groupArg,residual,exponent,lie,parameter,hm,hp,hn,div_eq_mul_inv,mul_assoc,mul_pow]
  · by_cases hp : z = 1 <;> simp [groupArg,residual,exponent,lie,parameter,hm,hp] <;> field_simp

section Map
variable {L : Type*} [Field L] (f : K →+* L)

omit [CharZero K] in
theorem map_residual : f (residual m z a b l) = residual m (f z) (f a) (f b) (f l) := by
  have h₁ : f z = 1 ↔ z = 1 := (map_eq_one_iff f f.injective)
  have h₂ : f z = -1 ↔ z = -1 := by rw [← map_one f, ← map_neg, f.injective.eq_iff]
  simp [residual,h₁,h₂,apply_ite f]

omit [CharZero K] in
theorem Adapted.map (h : Adapted m z a b l c) : Adapted m (f z) (f a) (f b) (f l) (f c) := by
  intro hm
  have h₁ : f z = 1 ↔ z = 1 := (map_eq_one_iff f f.injective)
  have h₂ : f z = -1 ↔ z = -1 := by rw [← map_one f, ← map_neg, f.injective.eq_iff]
  rw [h hm]
  simp [h₁,h₂,apply_ite f]

omit [CharZero K] in
theorem map_parameter : f (parameter m z l c) = parameter m (f z) (f l) (f c) := by
  have h₁ : f z = 1 ↔ z = 1 := (map_eq_one_iff f f.injective)
  have h₂ : f z = -1 ↔ z = -1 := by rw [← map_one f, ← map_neg, f.injective.eq_iff]
  simp [parameter,h₁,h₂,apply_ite f,map_ofNat]

end Map

omit [CharZero K] in
theorem difference_ne (hz : z ≠ 0) (h : ¬ (z = 1 ∨ z = -1)) : z - z⁻¹ ≠ 0 := by
  intro e
  apply h
  apply sq_eq_one_iff.mp
  rw [sq]
  exact (congrArg (z * ·) (sub_eq_zero.mp e)).trans (mul_inv_cancel₀ hz)

/-- Use the initial signed denominator at the two signs and the
antisymmetric difference elsewhere. -/
def denominator (z : Kˣ) (u : Kˣ) : Kˣ :=
  if h : (z : K) = 1 ∨ (z : K) = -1 then u
  else Units.mk0 _ (difference_ne _ z.ne_zero h)

omit [CharZero K] in
theorem denominator_sign (z u : Kˣ) (τ : K ≃+* K)
    (hz : τ z = (z : K)⁻¹) (hu : τ u = -(u : K)) :
    τ (denominator z u) = -(denominator z u : K) := by
  unfold denominator
  split
  · exact hu
  · simp [hz]

omit [CharZero K] in
theorem denominator_adapted (z u l : Kˣ) :
    Adapted m (z : K) (c * denominator z u) ((l⁻¹ * denominator z u : Kˣ) : K) l c := by
  intro _
  by_cases h : (z : K) = 1 ∨ (z : K) = -1
  · rw [ite_eq_left h, ← Units.val_mul, mul_inv_cancel_left]
  · rw [ite_eq_right h, denominator, dite_eq_right h, Units.val_mk0]

variable {E : Type*} [NormedField E] [CharZero E]

theorem residual_eq (z : E) (a b l : Eˣ) (χ : E →*₀ ℂ) :
    (RootFactor.residualLift ⟨if m then .doubled else .ordinary,a,χ⟩ z (l * b) : E) =
      residual m z a b l := by
  by_cases hm : m <;> simp [RootFactor.residualLift,RootFactor.residualArgument,
    RootFactor.active,RootFactor.argument,residual,hm]

end Langlands.Endoscopy.Weighted.PinnedArgument

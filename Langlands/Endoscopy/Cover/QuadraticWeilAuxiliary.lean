import Langlands.Endoscopy.Cover.QuadraticWeilChange

/-! # Continuous auxiliary cocycles for the quadratic relative Weil group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 NormalizedTwoCocycle.Extension
open scoped Classical QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_ring
  relative_topologicalGroup

variable {F : Type} [NontriviallyNormedField F] (d : F) (u : Fˣ)
local notation "W" => Relative d u
local notation "U" => MonoidHom.ker (parity d u)
local notation "I₀" => unitLift d u
local notation "J₀" => flipLift d u
local notation "A" => inducedAction U (parity_index d u)

private theorem action_unit (a : (Extension d)ˣ) (p : ℂˣ × ℂˣ) : A (I₀ a) p = p := by
  simp [inducedAction]

private theorem action_flip (p : ℂˣ × ℂˣ) : A J₀ p = p.swap := by
  simp [inducedAction]

private theorem flip_times_unit (a : (Extension d)ˣ) : J₀ * I₀ a = I₀ (star a) * J₀ := by
  apply NormalizedTwoCocycle.Extension.ext
  · change 1 * (if (-1 : ℤˣ) = 1 then a else star a) *
        (if (-1 : ℤˣ) = 1 ∨ (1 : ℤˣ) = 1 then 1 else scalarUnits d u) =
      star a * (if (1 : ℤˣ) = 1 then 1 else star 1) *
        (if (1 : ℤˣ) = 1 ∨ (-1 : ℤˣ) = 1 then 1 else scalarUnits d u)
    simp
  · simp [flipLift, unitLift]

private theorem flip_times_flip : J₀ * J₀ = I₀ (scalarUnits d u) := by
  apply NormalizedTwoCocycle.Extension.ext
  · change 1 * (if (-1 : ℤˣ) = 1 then 1 else star 1) *
        (if (-1 : ℤˣ) = 1 ∨ (-1 : ℤˣ) = 1 then 1 else scalarUnits d u) = scalarUnits d u
    simp
  · simp [flipLift, unitLift]

variable (η : (Extension d)ˣ →ₜ* ℂˣ) (b : ℂˣ)

/-- Prescribe the first coordinate on the kernel and on the chosen odd lift. -/
def inducedTwistAt (w : W) : ℂˣ × ℂˣ :=
  inducedTwist d u η.toMonoidHom w * (if w.right = 1 then 1 else dualHilbert b)

theorem inducedTwistAt_conj (w : W) :
    inducedTwistAt d u η b w = (b, 1) * inducedTwist d u η.toMonoidHom w * A w (b, 1)⁻¹ := by
  have h : w ∈ U ↔ w.right = 1 := Iff.rfl
  by_cases hw : w.right = 1
  · simp [inducedTwistAt, inducedAction, hw]
    apply Prod.ext <;> simp [mul_comm, mul_left_comm]
  · simp only [inducedTwistAt, ite_eq_right hw, inducedAction, MonoidHom.coe_mk,
      OneHom.coe_mk, ite_eq_right (mt h.mp hw)]
    change _ * (b, b⁻¹) = (b, 1) * _ * ((1 : ℂˣ)⁻¹, b⁻¹)
    ext <;> simp [mul_comm]

theorem inducedTwistAt_spec : IsAuxiliaryCocycle U (parity_index d u) (inducedTwistAt d u η b) := by
  have he : star (scalarUnits d u) = scalarUnits d u := by
    apply Units.ext
    rw [Units.coe_star, scalarUnits_val]
    ext <;> simp
  refine ⟨?_, ?_, ?_⟩
  · have h : Continuous (fun i : ℤˣ => if i = 1 then (1 : ℂˣ × ℂˣ) else dualHilbert b) :=
      continuous_of_discreteTopology
    have h' : Continuous (fun i : ℤˣ => if i = 1 then 1 else η (scalarUnits d u)) :=
      continuous_of_discreteTopology
    have hL := continuous_left (quadraticClass d u)
    have hR := continuous_right (quadraticClass d u)
    exact ((η.continuous.comp hL).prodMk
      ((η.continuous.comp ((extension_units_star_continuous d).comp hL)).mul
        (h'.comp hR))).mul (h.comp hR)
  · simp [inducedTwistAt, inducedTwist]
  · intro w z
    have hm : (w * z).left = w.left * (if w.right = 1 then z.left else star z.left) *
        (if w.right = 1 ∨ z.right = 1 then 1 else scalarUnits d u) := rfl
    simp only [inducedTwistAt, inducedTwist, hm, mul_right]
    rcases Int.units_eq_one_or w.right with hw | hw <;>
      rcases Int.units_eq_one_or z.right with hz | hz <;>
      apply Prod.ext <;>
      simp [inducedAction, hw, hz, star_mul', he, dualHilbert, mul_comm, mul_left_comm, mul_assoc]

theorem inducedTwist_spec : IsAuxiliaryCocycle U (parity_index d u) (inducedTwist d u η.toMonoidHom) := by
  have h : inducedTwistAt d u η 1 = inducedTwist d u η.toMonoidHom := by
    funext w
    simp [inducedTwistAt]
  rw [← h]
  exact inducedTwistAt_spec d u η 1

variable {d u} {r : Relative d u → ℂˣ × ℂˣ} (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)

/-- The continuous character obtained by restriction and first projection. -/
def auxiliaryCharacter : (Extension d)ˣ →ₜ* ℂˣ where
  toFun a := (r (I₀ a)).1
  map_one' := by rw [map_one, hr.2.1]; rfl
  map_mul' a c := by rw [map_mul, hr.2.2, action_unit]; rfl
  continuous_toFun := (hr.1.comp (unitLift_continuous d u)).fst

theorem auxiliaryCharacter_unit (a : (Extension d)ˣ) :
    r (I₀ a) = (auxiliaryCharacter hr a, auxiliaryCharacter hr (star a)) := by
  have h := congrArg r (flip_times_unit d u a)
  rw [hr.2.2, action_flip, hr.2.2, action_unit] at h
  refine Prod.ext rfl ?_
  have hf := congrArg Prod.fst h
  change (r J₀).1 * (r (I₀ a)).2 = (r (I₀ (star a))).1 * (r J₀).1 at hf
  rw [mul_comm] at hf
  exact mul_right_cancel hf

theorem auxiliaryCharacter_flip :
    r J₀ = ((r J₀).1, auxiliaryCharacter hr (scalarUnits d u) * (r J₀).1⁻¹) := by
  have h := congrArg r (flip_times_flip d u)
  rw [hr.2.2, action_flip] at h
  refine Prod.ext rfl ?_
  rw [eq_mul_inv_iff_mul_eq, mul_comm]
  exact congrArg Prod.fst h

theorem inducedTwistAt_character : inducedTwistAt d u (auxiliaryCharacter hr) (r J₀).1 = r := by
  funext w
  have hd : r w = r (I₀ w.left) * r (sectionMap (quadraticClass d u) w.right) := by
    have h := hr.2.2 (I₀ w.left) (sectionMap (quadraticClass d u) w.right)
    rw [action_unit] at h
    exact (congrArg r (inl_mul_sectionMap (quadraticClass d u) w)).symm.trans h
  rw [hd, auxiliaryCharacter_unit hr]
  rcases Int.units_eq_one_or w.right with hw | hw
  · rw [hw, show sectionMap (quadraticClass d u) 1 = 1 from rfl, hr.2.1]
    simp [inducedTwistAt, inducedTwist, hw]
  · rw [hw]
    conv_rhs => rhs; rw [show sectionMap (quadraticClass d u) (-1) = J₀ from rfl, auxiliaryCharacter_flip hr]
    apply Prod.ext <;> simp [inducedTwistAt, inducedTwist, hw, dualHilbert, mul_assoc]

theorem auxiliaryCharacter_inducedTwistAt :
    auxiliaryCharacter (inducedTwistAt_spec d u η b) = η := by
  apply DFunLike.ext
  intro a
  change (inducedTwistAt d u η b (I₀ a)).1 = _
  simp [inducedTwistAt, inducedTwist, unitLift]

theorem inducedTwistAt_flip : (inducedTwistAt d u η b J₀).1 = b := by
  simp [inducedTwistAt, inducedTwist, flipLift, dualHilbert]

/-- The two coordinates of continuous auxiliary cocycles, before taking
conjugacy classes. -/
def auxiliaryCocycleEquiv (d : F) (u : Fˣ) :
    {f : Relative d u → ℂˣ × ℂˣ // IsAuxiliaryCocycle (parity d u).ker (parity_index d u) f} ≃
      ((Extension d)ˣ →ₜ* ℂˣ) × ℂˣ where
  toFun f := (auxiliaryCharacter f.property, (f.val (flipLift d u)).1)
  invFun p := ⟨_, inducedTwistAt_spec d u p.1 p.2⟩
  left_inv f := Subtype.ext (inducedTwistAt_character f.property)
  right_inv p := Prod.ext (auxiliaryCharacter_inducedTwistAt p.1 p.2) (inducedTwistAt_flip p.1 p.2)

variable {v : Fˣ} {x : (Extension d)ˣ} (hx : Units.map (Algebra.norm F (S := Extension d)) x = u / v)
  {q : Relative d v → ℂˣ × ℂˣ} (hq : IsAuxiliaryCocycle (parity d v).ker (parity_index d v) q)

include hq in
theorem auxiliaryCocycle_changeFlip :
    IsAuxiliaryCocycle U (parity_index d u) (q ∘ changeFlip hx) := by
  refine ⟨hq.1.comp (changeFlipHomeo hx).continuous, by simp [hq.2.1], ?_⟩
  intro w z
  simp only [Function.comp_apply, map_mul, hq.2.2]
  rfl

theorem auxiliaryCharacter_changeFlip :
    auxiliaryCharacter (auxiliaryCocycle_changeFlip hx hq) = auxiliaryCharacter hq := by
  apply DFunLike.ext
  intro a
  change (q (changeFlip hx (I₀ a))).1 = (q (unitLift d v a)).1
  rw [changeFlip_unit]

/-- The odd coordinate picks up `η x`, while the character is unchanged. -/
theorem inducedTwistAt_changeFlip :
    inducedTwistAt d v η b ∘ changeFlip hx = inducedTwistAt d u η (η x * b) := by
  have h := inducedTwistAt_character (auxiliaryCocycle_changeFlip hx (inducedTwistAt_spec d v η b))
  rw [auxiliaryCharacter_changeFlip hx (inducedTwistAt_spec d v η b),
    auxiliaryCharacter_inducedTwistAt, Function.comp_apply,
    changeFlip_flip, (inducedTwistAt_spec d v η b).2.2, action_unit, Prod.fst_mul,
    inducedTwistAt_flip] at h
  rw [← h]
  have he : (inducedTwistAt d v η b (unitLift d v x)).1 = η x := by
    simp [inducedTwistAt, inducedTwist, unitLift]
  rw [he]

/-- The first coordinate on the kernel determines the dual conjugacy class. -/
theorem auxiliaryCharacter_eq_iff :
    auxiliaryCharacter hr = η ↔ ∃ p : ℂˣ × ℂˣ, ∀ w,
      r w = p * inducedTwist d u η.toMonoidHom w * A w p⁻¹ := by
  constructor
  · rintro rfl
    refine ⟨((r J₀).1, 1), fun w => ?_⟩
    rw [← inducedTwistAt_conj, inducedTwistAt_character hr]
  · rintro ⟨p, hp⟩
    apply DFunLike.ext
    intro y
    change (r (I₀ y)).1 = η y
    rw [hp, action_unit, mul_comm p, mul_assoc, mul_inv_cancel, mul_one]
    rfl

/-- The inverse comparison on the kernel for every continuous auxiliary cocycle. -/
theorem auxiliaryCharacter_thirdTwo [Fact (¬ IsSquare d)] {χ : (Extension d)ˣ →* ℂˣ}
    (hχ : IsChi d χ) (y : (Extension d)ˣ) :
    (chiValue d u χ (I₀ y) * (r (I₀ y)).1)⁻¹ =
      inverseRestriction χ (hilbertMap d y) * (auxiliaryCharacter hr y)⁻¹ :=
  thirdTwo_eq d u χ (auxiliaryCharacter hr).toMonoidHom y hχ

end Langlands.Endoscopy.Cover.EndoscopicSL2

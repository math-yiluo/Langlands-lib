import Langlands.Endoscopy.Cover.QuadraticWeilChange
import Langlands.Endoscopy.Cover.QuadraticWeilConjugacy

/-! # Transport of relative parameters and ambient matrices -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative Data.SL2EllipticTorus
open scoped Classical
attribute [local instance] quadraticSmul quadraticAction

variable {F : Type} [Field F] {d : F} {u v : Fˣ} {x : (Extension d)ˣ}
  (hx : Units.map (Algebra.norm F (S := Extension d)) x = u / v)
  {a : Relative d u → SL2.Dual} {c : Relative d v → SL2.Dual}

/-- The two actions agree after pullback, since they only involve parity. -/
theorem dualAct_changeFlip (w : Relative d u) (t : SL2.Dual) :
    TransferFactor.dualAct (parity d v) latticeSign (changeFlip hx w) t =
    TransferFactor.dualAct (parity d u) latticeSign w t := rfl

theorem isDualCocycle_changeFlip (hc : IsDualCocycle (parity d v) latticeSign c) :
    IsDualCocycle (parity d u) latticeSign (c ∘ changeFlip hx) := by
  intro w z
  simp only [Function.comp_apply, map_mul]
  exact hc _ _

/-- Pullback along a change of lift, with inverse given by pullback along its inverse. -/
def changeFlipCocycles :
    {f : Relative d v → SL2.Dual // IsDualCocycle (parity d v) latticeSign f} ≃
    {f : Relative d u → SL2.Dual // IsDualCocycle (parity d u) latticeSign f} where
  toFun b := ⟨b.val ∘ changeFlip hx, isDualCocycle_changeFlip hx b.property⟩
  invFun b := ⟨b.val ∘ (changeFlip hx).symm, by
    intro w z
    simp only [Function.comp_apply, map_mul]
    exact b.property _ _⟩
  left_inv b := Subtype.ext (funext fun w => congrArg b.val ((changeFlip hx).apply_symm_apply w))
  right_inv b := Subtype.ext (funext fun w => congrArg b.val ((changeFlip hx).symm_apply_apply w))

theorem relativeSection_changeFlip (w : Relative d u) :
    relativeSection d v (changeFlip hx w) = relativeSection d u w := by
  rw [relativeSection, relativeSection, weylHom_apply, weylHom_apply]
  rfl

theorem relativeMatrix_changeFlip (hc : IsDualCocycle (parity d v) latticeSign c)
    (w : Relative d u) :
    relativeMatrix hc (changeFlip hx w) = relativeMatrix (isDualCocycle_changeFlip hx hc) w := by
  rw [relativeMatrix_apply, relativeSection_changeFlip, relativeMatrix_apply]
  rfl

variable [Fact (¬ IsSquare d)] [CharZero F] (hl : LocalClasses d)
  (hu : u ∉ normSubgroup d) (hv : v ∉ normSubgroup d)

include hl hu hv in
theorem relativePair_changeFlip (hc : IsDualCocycle (parity d v) latticeSign c) :
    relativePair d u (c ∘ changeFlip hx) = relativePair d v c := by
  apply MonoidHom.ext
  intro z
  obtain ⟨b, rfl⟩ := hilbertMap_surjective z
  rw [relativePair_apply hl hu (isDualCocycle_changeFlip hx hc), relativePair_apply hl hv hc,
    Function.comp_apply, changeFlip_unit]

include hl hu hv in
/-- The equation on the odd lift is the full obstruction to conjugating by a
specified dual torus element when the two characters agree. -/
theorem relativeMatrix_changeFlip_conj_iff (ha : IsDualCocycle (parity d u) latticeSign a)
    (hc : IsDualCocycle (parity d v) latticeSign c)
    (hp : relativePair d u a = relativePair d v c) (t : SL2.Dual) :
    (∀ w, relativeMatrix hc (changeFlip hx w) =
      SL2.j t * relativeMatrix ha w * (SL2.j t)⁻¹) ↔
      c (changeFlip hx (flipLift d u)) = a (flipLift d u) * (t ^ 2)⁻¹ := by
  let b := c ∘ changeFlip hx
  have hb : IsDualCocycle (parity d u) latticeSign b := isDualCocycle_changeFlip hx hc
  have he : relativePair d u b = relativePair d u a := (relativePair_changeFlip hx hl hu hv hc).trans hp.symm
  simp only [relativeMatrix_changeFlip hx hc, relativeMatrix_conj_iff]
  change (∀ w, b w = a w * (TransferFactor.dualAct (parity d u) latticeSign w t * t⁻¹)) ↔
    b (flipLift d u) = a (flipLift d u) * (t ^ 2)⁻¹
  have ht : (t ^ 2)⁻¹ = t⁻¹ * t⁻¹ := by erw [sq, mul_inv]
  rw [ht]
  constructor
  · intro h
    have h' := h (flipLift d u)
    erw [dualAct_flipLift] at h'
    exact h'
  · intro h w
    have eb := congrFun (relativeParameterAt_pair hl hu hb) w
    have ea := congrFun (relativeParameterAt_pair hl hu ha) w
    rw [← eb, ← ea, relativeParameterAt, relativeParameterAt, he, dualAct_parity]
    split_ifs
    · erw [mul_inv_cancel, mul_one, mul_one]
    · erw [h, mul_assoc]

include hl hu hv in
/-- In the normalized χ-embedding one may take the explicit conjugator `χ x`. -/
theorem relativeChiMatrix_changeFlip {χ : (Extension d)ˣ →* ℂˣ} (hχ : IsChi d χ)
    (w : Relative d u) :
    relativeChiMatrix v χ (changeFlip hx w) =
      torus (χ x) * relativeChiMatrix u χ w * (torus (χ x))⁻¹ := by
  let θ := inverseRestriction χ
  let t := zpowersHom ℂˣ (χ x)
  have ht : SL2.j t = torus (χ x) := by
    change torus (χ x ^ (1 : ℤ)) = _
    rw [zpow_one]
  rw [← ht]
  refine (relativeMatrix_changeFlip_conj_iff hx hl hu hv (relativeParameter_cocycle d u θ)
    (relativeParameter_cocycle d v θ) (by rw [relativePair_parameter, relativePair_parameter]) t).mpr ?_ w
  rw [relativeParameter_flip]
  refine Eq.trans ?_ (one_mul ((t ^ 2)⁻¹ : SL2.Dual)).symm
  dsimp only [θ]
  rw [relativeParameter_chi d v hχ, chiValue_eq, changeFlip_left]
  have ef : (flipLift d u).left * (if (flipLift d u).right = 1 then 1 else x) = x := by
    simp [flipLift]
  rw [ef]
  apply SL2.j_injective
  apply congrArg torus
  change zpowersHom ℂˣ (χ x ^ 2)⁻¹ (ofAdd 1) = (t ^ 2)⁻¹ (ofAdd 1)
  erw [MonoidHom.inv_apply, sq t, MonoidHom.mul_apply]
  change ((χ x ^ 2)⁻¹) ^ (1 : ℤ) = (χ x ^ (1 : ℤ) * χ x ^ (1 : ℤ))⁻¹
  rw [zpow_one, zpow_one, sq]

end Langlands.Endoscopy.Cover.EndoscopicSL2

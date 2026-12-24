import Langlands.Endoscopy.Weighted.LatticeExponential
import Langlands.Endoscopy.Weighted.TorusLogNaturality

/-! # Dual and logarithmic complexes from cocharacters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal LatticeExponential WeylCup Multiplicative

variable {W X Y X' Y' A : Type} [Group W] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup A]

/-- The differential on cocharacters with its two actions. -/
structure CocharacterComplex (W X Y : Type) [Group W] [AddCommGroup X] [AddCommGroup Y] where
  act₀ : Representation ℤ W X
  act₁ : Representation ℤ W Y
  d : X →+ Y
  equivariant : ∀ w x, d (act₀ w x) = act₁ w (d x)

namespace CocharacterComplex

/-- Contragredient action on complex dual points. -/
def dualAction (ρ : Representation ℤ W X) : W →* MulAut (Dual X) where
  toFun w :=
    { toFun := dualMap (ρ w⁻¹).toAddMonoidHom
      invFun := dualMap (ρ w).toAddMonoidHom
      left_inv := by
        intro b
        apply MonoidHom.ext
        intro x
        change b (ofAdd (ρ w⁻¹ (ρ w x.toAdd))) = _
        rw [ρ.inv_self_apply]
        rfl
      right_inv := by
        intro b
        apply MonoidHom.ext
        intro x
        change b (ofAdd (ρ w (ρ w⁻¹ x.toAdd))) = _
        rw [ρ.self_inv_apply]
        rfl
      map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro b
    apply MonoidHom.ext
    intro x
    change b (ofAdd (ρ (1 : W)⁻¹ x.toAdd)) = _
    rw [inv_one, map_one]
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro b
    apply MonoidHom.ext
    intro x
    change b (ofAdd (ρ (g * h)⁻¹ x.toAdd)) = _
    rw [mul_inv_rev, map_mul]
    rfl

/-- Contragredient action on additive forms. -/
def formAction (ρ : Representation ℤ W X) : W →* MulAut (Forms X A) where
  toFun w :=
    { toFun := formMap (ρ w⁻¹).toAddMonoidHom
      invFun := formMap (ρ w).toAddMonoidHom
      left_inv := by
        intro b
        apply toAdd.injective
        apply AddMonoidHom.ext
        intro x
        change b.toAdd (ρ w⁻¹ (ρ w x)) = _
        rw [ρ.inv_self_apply]
      right_inv := by
        intro b
        apply toAdd.injective
        apply AddMonoidHom.ext
        intro x
        change b.toAdd (ρ w (ρ w⁻¹ x)) = _
        rw [ρ.self_inv_apply]
      map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro b
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro x
    change b.toAdd (ρ (1 : W)⁻¹ x) = _
    rw [inv_one, map_one]
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro b
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro x
    change b.toAdd (ρ (g * h)⁻¹ x) = _
    rw [mul_inv_rev, map_mul]
    rfl

variable (D : CocharacterComplex W X Y)

/-- Dualization reverses the two degrees. -/
def dual (reg : (W → Dual Y) → Prop) : TorusComplex W (Dual Y) (Dual X) where
  act₀ := dualAction D.act₁
  act₁ := dualAction D.act₀
  d := dualMap D.d
  equivariant w b := by
    apply MonoidHom.ext
    intro x
    change b (ofAdd (D.act₁ w⁻¹ (D.d x.toAdd))) = b (ofAdd (D.d (D.act₀ w⁻¹ x.toAdd)))
    rw [D.equivariant]
  regular := reg

/-- Logarithms need no regularity condition on the chosen lifts. -/
def logarithms : TorusComplex W (Forms Y ℂ) (Forms X ℂ) where
  act₀ := formAction D.act₁
  act₁ := formAction D.act₀
  d := formMap D.d
  equivariant w b := by
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro x
    change b.toAdd (D.act₁ w⁻¹ (D.d x)) = b.toAdd (D.d (D.act₀ w⁻¹ x))
    rw [D.equivariant]
  regular _ := True

def exponential (reg : (W → Dual Y) → Prop) :
    D.logarithms.Map (restrict (MonoidHom.id W) (D.dual reg)) where
  f₀ := exp Y
  f₁ := exp X
  eq₀ w := exp_map (D.act₁ w⁻¹).toAddMonoidHom
  eq₁ w := exp_map (D.act₀ w⁻¹).toAddMonoidHom
  comm := exp_map D.d
  regular _ _ := trivial

/-- A covariant map in the two cocharacter degrees. -/
structure Map (D : CocharacterComplex W X Y) (D' : CocharacterComplex W X' Y') where
  f₀ : X →+ X'
  f₁ : Y →+ Y'
  eq₀ : ∀ w x, f₀ (D.act₀ w x) = D'.act₀ w (f₀ x)
  eq₁ : ∀ w y, f₁ (D.act₁ w y) = D'.act₁ w (f₁ y)
  comm : ∀ x, f₁ (D.d x) = D'.d (f₀ x)

namespace Map
variable {D} {D' : CocharacterComplex W X' Y'} (f : D.Map D')

def dual {reg : (W → Dual Y) → Prop} {reg' : (W → Dual Y') → Prop}
    (hr : ∀ z, reg' z → reg (dualMap f.f₁ ∘ z)) : (D'.dual reg').Map (D.dual reg) where
  f₀ := dualMap f.f₁
  f₁ := dualMap f.f₀
  eq₀ w b := by
    apply MonoidHom.ext
    intro y
    change b (ofAdd (D'.act₁ w⁻¹ (f.f₁ y.toAdd))) = b (ofAdd (f.f₁ (D.act₁ w⁻¹ y.toAdd)))
    rw [f.eq₁]
  eq₁ w b := by
    apply MonoidHom.ext
    intro x
    change b (ofAdd (D'.act₀ w⁻¹ (f.f₀ x.toAdd))) = b (ofAdd (f.f₀ (D.act₀ w⁻¹ x.toAdd)))
    rw [f.eq₀]
  comm b := by
    apply MonoidHom.ext
    intro x
    change b (ofAdd (D'.d (f.f₀ x.toAdd))) = b (ofAdd (f.f₁ (D.d x.toAdd)))
    rw [f.comm]
  regular := hr

def logarithms : D'.logarithms.Map D.logarithms where
  f₀ := formMap f.f₁
  f₁ := formMap f.f₀
  eq₀ w b := by
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro y
    change b.toAdd (D'.act₁ w⁻¹ (f.f₁ y)) = b.toAdd (f.f₁ (D.act₁ w⁻¹ y))
    rw [f.eq₁]
  eq₁ w b := by
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro x
    change b.toAdd (D'.act₀ w⁻¹ (f.f₀ x)) = b.toAdd (f.f₀ (D.act₀ w⁻¹ x))
    rw [f.eq₀]
  comm b := by
    apply toAdd.injective
    apply AddMonoidHom.ext
    intro x
    change b.toAdd (D'.d (f.f₀ x)) = b.toAdd (f.f₁ (D.d x))
    rw [f.comm]
  regular _ _ := trivial

end Map
end CocharacterComplex
end Langlands.Endoscopy.Weighted

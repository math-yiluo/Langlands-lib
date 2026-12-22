import Langlands.Endoscopy.Principal.TorusComplex
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

/-! # Logarithms of a dual torus cocycle -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal

variable {Γ A B R S : Type*} [Group Γ] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {L : TorusComplex Γ A B} {Y : TorusComplex Γ R S}

/-- A lift of both components, without any cocycle condition upstairs.
Logarithms and integral periods are written multiplicatively. -/
structure TorusLogarithm (p : L.Map Y) (z : (Γ → R) × S) where
  l : Γ → A
  s : B
  exp_l : ∀ g, p.f₀ (l g) = z.1 g
  exp_s : p.f₁ s = z.2

namespace TorusLogarithm
variable (p : L.Map Y)

def act₀ (g : Γ) (a : p.f₀.ker) : p.f₀.ker :=
  ⟨L.act₀ g a, by rw [MonoidHom.mem_ker, p.eq₀, MonoidHom.mem_ker.mp a.property, map_one]⟩

def act₁ (g : Γ) (a : p.f₁.ker) : p.f₁.ker :=
  ⟨L.act₁ g a, by rw [MonoidHom.mem_ker, p.eq₁, MonoidHom.mem_ker.mp a.property, map_one]⟩

def d (a : p.f₀.ker) : p.f₁.ker :=
  ⟨L.d a, by rw [MonoidHom.mem_ker, p.comm, MonoidHom.mem_ker.mp a.property, map_one]⟩

variable {p} {z z' : (Γ → R) × S} (t : TorusLogarithm p z) (hz : Y.IsCycle z)

/-- The point coboundary divided by the image of the lifted cochain. -/
def b (g : Γ) : p.f₁.ker :=
  ⟨L.act₁ g t.s / t.s / L.d (t.l g), by
    rw [MonoidHom.mem_ker, map_div, map_div, p.eq₁, p.comm, t.exp_s, t.exp_l, hz.2.2,
      div_eq_one, div_eq_mul_inv, mul_comm]⟩

/-- The ordinary coboundary of the lifted cochain. -/
def c (g h : Γ) : p.f₀.ker :=
  ⟨t.l g * L.act₀ g (t.l h) / t.l (g * h), by
    rw [MonoidHom.mem_ker, map_div, map_mul, p.eq₀, t.exp_l, t.exp_l, t.exp_l,
      hz.2.1, div_self']⟩

theorem first (g h : Γ) :
    t.b hz (g * h) = t.b hz g * act₁ p g (t.b hz h) * d p (t.c hz g h) := by
  apply Subtype.ext
  simp only [b, c, act₁, d, Subgroup.coe_mul, map_mul, map_div, L.equivariant, MulAut.mul_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

theorem second (g h k : Γ) :
    t.c hz (g * h) k * t.c hz g h = act₀ p g (t.c hz h k) * t.c hz g (h * k) := by
  apply Subtype.ext
  simp only [c, act₀, Subgroup.coe_mul, map_mul, map_div, MulAut.mul_apply, mul_assoc g h k]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

def mul (u : TorusLogarithm p z') : TorusLogarithm p (z * z') where
  l g := t.l g * u.l g
  s := t.s * u.s
  exp_l g := by rw [map_mul, t.exp_l, u.exp_l]; rfl
  exp_s := by rw [map_mul, t.exp_s, u.exp_s]; rfl

theorem mul_b (u : TorusLogarithm p z') (hz' : Y.IsCycle z')
    (h : Y.IsCycle (z * z')) (g : Γ) : (t.mul u).b h g = t.b hz g * u.b hz' g := by
  apply Subtype.ext
  simp only [b, mul, Subgroup.coe_mul, map_mul, mul_div_mul_comm]

theorem mul_c (u : TorusLogarithm p z') (hz' : Y.IsCycle z')
    (h : Y.IsCycle (z * z')) (g k : Γ) :
    (t.mul u).c h g k = t.c hz g k * u.c hz' g k := by
  apply Subtype.ext
  simp only [c, mul, Subgroup.coe_mul, map_mul]
  rw [mul_mul_mul_comm (t.l g), mul_div_mul_comm]

/-- Lift a change of dual representative by the coboundary of any logarithm. -/
def shift (a : A) : TorusLogarithm p (z * Y.boundary (p.f₀ a)) where
  l g := t.l g * (a⁻¹ * L.act₀ g a)
  s := t.s * L.d a
  exp_l g := by rw [map_mul, map_mul, map_inv, p.eq₀, t.exp_l]; rfl
  exp_s := by rw [map_mul, t.exp_s, p.comm]; rfl

theorem shift_b (a : A) (h : Y.IsCycle (z * Y.boundary (p.f₀ a))) (g : Γ) :
    (t.shift a).b h g = t.b hz g := by
  apply Subtype.ext
  simp only [b, shift, map_mul, map_inv, L.equivariant]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

theorem shift_c (a : A) (h : Y.IsCycle (z * Y.boundary (p.f₀ a))) (g k : Γ) :
    (t.shift a).c h g k = t.c hz g k := by
  apply Subtype.ext
  simp only [c, shift, map_mul, map_inv, MulAut.mul_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

variable (u : TorusLogarithm p z)

def diff₀ (g : Γ) : p.f₀.ker :=
  ⟨u.l g / t.l g, by rw [MonoidHom.mem_ker, map_div, u.exp_l, t.exp_l, div_self']⟩

def diff₁ : p.f₁.ker :=
  ⟨u.s / t.s, by rw [MonoidHom.mem_ker, map_div, u.exp_s, t.exp_s, div_self']⟩

theorem diff_b (g : Γ) :
    u.b hz g / t.b hz g = act₁ p g (t.diff₁ u) / t.diff₁ u / d p (t.diff₀ u g) := by
  apply Subtype.ext
  simp only [b, diff₀, diff₁, act₁, d, Subgroup.coe_div, map_div]
  apply Additive.ofMul.injective
  simp only [ofMul_div]
  abel

theorem diff_c (g h : Γ) :
    u.c hz g h / t.c hz g h =
      act₀ p g (t.diff₀ u h) / t.diff₀ u (g * h) * t.diff₀ u g := by
  apply Subtype.ext
  simp only [c, diff₀, act₀, Subgroup.coe_div, Subgroup.coe_mul, map_div]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

end TorusLogarithm
end Langlands.Endoscopy.Weighted

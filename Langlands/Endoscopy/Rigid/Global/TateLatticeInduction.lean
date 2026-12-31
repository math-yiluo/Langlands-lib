import Langlands.Endoscopy.Rigid.Global.TateLatticeDegree
import Langlands.Endoscopy.Rigid.Global.TateSection

/-! # Inducing a local expression for a two-cocycle on a lattice -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

universe u

variable {G D X J : Type u} [Group G] [Group D] [AddCommGroup X] [DistribMulAction G X]
    [AddCommGroup J] [DistribMulAction G J] {δ : D →* G} (s : TateSection δ)

local notation "W" => G ⧸ δ.range

/-- A two-cocycle on the module of homomorphisms, expressed by evaluation. -/
def Cocycle (z : G → G → X →+ J) : Prop :=
  ∀ g h k x, g • z h k (g⁻¹ • x) + z g (h*k) x = z (g*h) k x + z g h x

/-- The translate of the projection onto the distinguished coordinate. -/
def translated (P : J →+ J) (w : W) : J →+ J :=
  (DistribMulAction.toAddMonoidEnd G J (s.rep w)).comp (pre P (s.rep w)⁻¹)

theorem translated_apply (P : J →+ J) (w : W) (a : J) :
    translated s P w a = s.rep w • P ((s.rep w)⁻¹ • a) := rfl

private theorem step_inv (g : G) (w : W) :
    (s.rep (g⁻¹ • w))⁻¹ * g⁻¹ = (δ (s.step g w))⁻¹ * (s.rep w)⁻¹ := by
  rw [← mul_inv_rev, ← mul_inv_rev, s.rep_step]

theorem translated_smul (P : J →+ J) (hP : ∀ d a, P (δ d • a) = δ d • P a)
    (g : G) (w : W) (a : J) : translated s P w (g • a) = g • translated s P (g⁻¹ • w) a := by
  rw [translated_apply, translated_apply, ← mul_smul g, ← s.rep_step, mul_smul, ← hP,
    ← mul_smul, ← mul_smul]
  have e : (s.rep w)⁻¹ * g = δ (s.step g w) * (s.rep (g⁻¹ • w))⁻¹ := by
    apply (inv_mul_eq_iff_eq_mul).mpr
    rw [← mul_assoc, s.rep_step, mul_assoc, mul_inv_cancel, mul_one]
  rw [e]

/-- Adjustment for inducing the restriction of the original cocycle. -/
private def changeSection (z : G → G → X →+ J) (g : G) (w : W) : X →+ J :=
  z g (s.rep (g⁻¹ • w)) - z (s.rep w) (δ (s.step g w))

private theorem changeSection_spec (z : G → G → X →+ J) (hz : Cocycle z)
    (g h : G) (w : W) (x : X) :
    z g h x = s.rep w • z (δ (s.step g w)) (δ (s.step h (g⁻¹ • w))) ((s.rep w)⁻¹ • x) +
      (g • changeSection s z h (g⁻¹ • w) (g⁻¹ • x) - changeSection s z (g*h) w x +
        changeSection s z g w x) := by
  simp only [changeSection, AddMonoidHom.sub_apply, smul_sub, s.step_mul, map_mul,
    mul_inv_rev, mul_smul]
  have h₁ := hz (s.rep w) (δ (s.step g w)) (δ (s.step h (g⁻¹ • w))) x
  have h₂ := hz g (s.rep (g⁻¹ • w)) (δ (s.step h (g⁻¹ • w))) x
  rw [s.rep_step] at h₁ h₂
  rw [eq_sub_iff_add_eq.mpr h₁, eq_sub_iff_add_eq.mpr h₂,
    eq_sub_iff_add_eq.mpr (hz g h (s.rep (h⁻¹ • g⁻¹ • w)) x)]
  abel

/-- The induced primitive including the change of section. -/
def primitive (P : J →+ J) (z : G → G → X →+ J) (b : D → X →+ J) (g : G) (w : W) : X →+ J :=
  (translated s P w).comp (changeSection s z g w) +
    (DistribMulAction.toAddMonoidEnd G J (s.rep w)).comp (pre (b (s.step g w)) (s.rep w)⁻¹)

theorem primitive_apply (P : J →+ J) (z : G → G → X →+ J) (b : D → X →+ J)
    (g : G) (w : W) (x : X) : primitive s P z b g w x =
    translated s P w (z g (s.rep (g⁻¹ • w)) x - z (s.rep w) (δ (s.step g w)) x) +
    s.rep w • b (s.step g w) ((s.rep w)⁻¹ • x) := rfl

theorem induced_weight (l : X →+ ℤ) (hl : ∀ d x, l ((δ d)⁻¹ • x) = l x)
    (g : G) (w : W) (x : X) :
    pre l (s.rep (g⁻¹ • w))⁻¹ (g⁻¹ • x) = pre l (s.rep w)⁻¹ x := by
  rw [pre_apply, pre_apply, ← mul_smul, step_inv, mul_smul, hl]

/-- Transport a local equation along the orbit of the distinguished coordinate. -/
theorem induce (P : J →+ J) (hP : ∀ d a, P (δ d • a) = δ d • P a)
    (z : G → G → X →+ J) (hz : Cocycle z) (k : D → D → J) (l : X →+ ℤ)
    (b : D → X →+ J) (hb : ∀ d e x, P (z (δ d) (δ e) x) = l x • k d e +
      (δ d • b e ((δ d)⁻¹ • x) - b (d*e) x + b d x)) (g h : G) (w : W) (x : X) :
    translated s P w (z g h x) = pre l (s.rep w)⁻¹ x •
        (s.rep w • k (s.step g w) (s.step h (g⁻¹ • w))) +
      (g • primitive s P z b h (g⁻¹ • w) (g⁻¹ • x) - primitive s P z b (g*h) w x +
        primitive s P z b g w x) := by
  rw [changeSection_spec s z hz g h w x, map_add, map_add, map_sub, translated_smul s P hP g,
    translated_apply, inv_smul_smul, hb, smul_add, smul_add, smul_sub, ← mul_smul,
    s.rep_step, mul_smul, smul_comm (s.rep w)]
  have act (g : G) (j : J) : DistribSMul.toAddMonoidHom J g j = g • j := rfl
  simp only [primitive, act, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    DistribMulAction.toAddMonoidEnd_apply, pre_apply, smul_add, s.step_mul]
  rw [← mul_smul (s.rep (g⁻¹ • w))⁻¹, step_inv, mul_smul]
  abel

end Langlands.Endoscopy.Rigid.Global.TateLattice

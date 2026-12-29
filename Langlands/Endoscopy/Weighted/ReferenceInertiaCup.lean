import Langlands.Endoscopy.Weighted.ReferenceInertiaSplitting
import Langlands.Endoscopy.Weighted.ReferencePairTransport

/-! # Inertial triviality of the reference cup over integral degrees -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.WordPair
open Principal groupCohomology Multiplicative
open scoped Classical
set_option maxHeartbeats 1600000

variable {Γ N : Type} [Group Γ] [CommGroup N] [MulDistribMulAction Γ N]
  {ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ}
  (P : WordPair Γ N ι)

/-- Inertia acts trivially on the two logarithm groups and the original
cochains are trivial on inertia. No condition on the action on geometric
points or on the coefficient module is imposed. -/
structure Unramified where
  degree : Γ →* Multiplicative ℤ
  φ : Γ
  lift : degree φ = ofAdd 1
  geometric : ∀ i, degree i = 1 → P.x.1 i = 1
  dual : ∀ i, degree i = 1 → P.z.1 i = 1
  first : ∀ i, degree i = 1 → ∀ a, P.L.act₀ i a = a
  second : ∀ i, degree i = 1 → ∀ b, P.L.act₁ i b = b

/-- Use the same logarithm at equal values of the parameter, taking the
identity above the identity. -/
def normalizedLog : TorusLogarithm P.p P.z where
  l g := if P.z.1 g = 1 then 1 else (P.h₀ (P.z.1 g)).choose
  s := (P.h₁ P.z.2).choose
  exp_l g := by
    split
    · next h => rw [map_one,h]
    · exact (P.h₀ _).choose_spec
  exp_s := (P.h₁ _).choose_spec

namespace Unramified
variable {P} (u : P.Unramified) {i : Γ} (hi : u.degree i = 1)
include hi

theorem log_one : P.normalizedLog.l i = 1 := by
  simp only [normalizedLog,ite_eq_left (u.dual i hi)]

theorem log_right (g : Γ) : P.normalizedLog.l (g * i) = P.normalizedLog.l g := by
  have h : P.z.1 (g * i) = P.z.1 g := by rw [P.hz.2.1,u.dual i hi,map_one,mul_one]
  simp only [normalizedLog,h]

theorem log_left (g : Γ) : P.normalizedLog.l (i * g) = P.normalizedLog.l g := by
  have hk : u.degree (g⁻¹ * i * g) = 1 := by rw [map_mul,map_mul,map_inv,hi,mul_one,inv_mul_cancel]
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using u.log_right hk g

theorem left (g : Γ) : (P.E.boundary P.normalizedLog P.hz).cup P.x (i,g) = 1 := by
  have hb : P.normalizedLog.b P.hz i = 1 := by
    apply Subtype.ext
    simp only [TorusLogarithm.b,u.second i hi,u.log_one hi,map_one,div_self',OneMemClass.coe_one]
  have hc : P.normalizedLog.c P.hz i g = 1 := by
    apply Subtype.ext
    simp only [TorusLogarithm.c,u.first i hi,u.log_one hi,u.log_left hi,one_mul,div_self',OneMemClass.coe_one]
  change P.E.left _ (P.X.act₀ i (P.x.1 g)) * P.E.right _ (P.X.act₁ (i * g) P.x.2) = 1
  rw [hb,hc,map_one,map_one,MonoidHom.one_apply,MonoidHom.one_apply,one_mul]

theorem right (g : Γ) : (P.E.boundary P.normalizedLog P.hz).cup P.x (g,i) = 1 := by
  have hc : P.normalizedLog.c P.hz g i = 1 := by
    apply Subtype.ext
    simp only [TorusLogarithm.c,u.log_one hi,u.log_right hi,map_one,mul_one,div_self',OneMemClass.coe_one]
  change P.E.left _ (P.X.act₀ g (P.x.1 i)) * P.E.right _ (P.X.act₁ (g * i) P.x.2) = 1
  rw [hc,u.geometric i hi,map_one,map_one,map_one,MonoidHom.one_apply,one_mul]

omit hi in
def splitting : InertiaSplitting ((P.E.boundary P.normalizedLog P.hz).cup P.x) where
  degree := u.degree
  φ := u.φ
  lift := u.lift
  left _ := u.left
  right _ := u.right

omit hi in
include u in
theorem value : (P.E.boundary P.normalizedLog P.hz).value P.hx = 0 := by
  apply (H2π_eq_zero_iff _).mpr
  exact (coboundariesOfIsMulCoboundary₂
    (u.splitting.coboundary ((P.E.boundary P.normalizedLog P.hz).cup_cycle P.hx))).property

omit hi in
include u in
theorem scalar : P.scalar = 1 := by
  change P.E.pair P.h₀ P.h₁ ι P.x P.z = 1
  rw [P.E.pair_eq P.h₀ P.h₁ ι P.normalizedLog P.hx P.hz,u.value,map_zero]
  rfl

end Unramified
end Langlands.Endoscopy.Weighted.WeylCup.WordPair

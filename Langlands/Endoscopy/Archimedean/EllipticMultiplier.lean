import Langlands.Endoscopy.Archimedean.EllipticParameter

/-! # Change of twisting character on elliptic lifts -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace Multiplier

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
  {B : TwistedSpace G X} {ω ω' : G →* ℂ} (C : Multiplier B ω ω')

/-- The opposite change of character, with reciprocal multiplier. -/
def reverse : Multiplier B ω' ω where
  char :=
    { toFun := fun g => (C.char g)⁻¹
      map_one' := by simp
      map_mul' := by intro g h; simp [mul_comm] }
  continuous := C.continuous.inv₀ C.char_ne_zero
  factor γ := (C.factor γ)⁻¹
  nonzero γ := inv_ne_zero (C.nonzero γ)
  left g γ := by
    change (C.factor (B.left g γ))⁻¹ = (C.char g)⁻¹ * (C.factor γ)⁻¹
    rw [C.left, mul_inv]
  right γ g := by
    change (C.factor (B.right γ g))⁻¹ * ω' g = ω g * (C.factor γ)⁻¹ * (C.char g)⁻¹
    field_simp [C.nonzero, C.char_ne_zero]
    linear_combination -(C.right γ g)

theorem reverse_norm (hc : ∀ γ, ‖C.factor γ‖ = 1) (γ : X) : ‖C.reverse.factor γ‖ = 1 := by
  change ‖(C.factor γ)⁻¹‖ = 1
  rw [norm_inv, hc, inv_one]

end Multiplier

/-- Reciprocal unitary multipliers give mutually inverse changes of lifts.
They respect ellipticity and commute with the imaginary twist action.
They also respect zero normalization if the modifying character is trivial
on the fixed split group. -/
def EllipticMultiplierStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} {B : TwistedSpace G X} {ω ω' : G →* ℂ}
    (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1),
    (∀ q : NormalizerLift.{u,v,w} B ω',
      (q.modify C.reverse (C.reverse_norm hc)).modify C hc = q) ∧
    ∀ p : NormalizerLift.{u,v,w} B ω,
      (p.modify C hc).modify C.reverse (C.reverse_norm hc) = p ∧
      ((p.modify C hc).IsElliptic P₀ ↔ p.IsElliptic P₀) ∧
      (∀ {n : ℕ} (H : Height B n) (z : PW.imaginary n),
        (p.twist H z).modify C hc = (p.modify C hc).twist H z) ∧
      ((∀ a ∈ fixedSplit R B, C.char a = 1) →
        ((p.modify C hc).IsEllipticZero P₀ ↔ p.IsEllipticZero P₀))

end Langlands.Endoscopy.Archimedean

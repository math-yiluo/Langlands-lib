import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionStatement
import Langlands.Representation.RealReductive.CartanLeviOrbitalIntegral
import Langlands.Representation.RealReductive.CartanLeviDenominator

/-! # Reduction of the invariant integral to the Levi group -/

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

/-- The invariant integral of a continuous function with integrable orbit function reduces
to the Levi invariant integral of the constant term slice of its compact average. -/
theorem invariantIntegralLeviReduction : InvariantIntegralLeviReductionStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R 𝔥 h𝔥 P hSplit Φ hΦ had μ _ μH _ _ ν hν μL _ μT _ _ νL hνL _ _ μN _
  obtain ⟨c, hc, horbit⟩ :=
    P.exists_cartanOrbitalIntegral_levi_reduction h𝔥 hSplit hΦ μ μH ν hν μL μT νL hνL μN
  refine ⟨c, hc, ?_⟩
  intro f hf x hx hInt t Y htY u
  obtain ⟨hu, he⟩ := horbit f hf x.val.1 hx t Y htY hInt
  refine ⟨hu, ?_⟩
  intro w hw
  have hd := P.signedWeylDenominator_levi_reduction h𝔥 hSplit hΦ had x hx t Y htY w hw
  dsimp only at hd
  rw [invariantIntegral, invariantIntegral, he, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_mul, mul_div_assoc]
  dsimp only
  conv_rhs => rw [mul_assoc (c : ℂ), ← mul_assoc _ _ (cartanOrbitalIntegral _ _ _ _), ← hd]
  ac_rfl

end Langlands.RealReductive

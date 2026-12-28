import Langlands.Endoscopy.TwistedTransferFactor.DualChart
import Langlands.Endoscopy.Nonstandard.UnitTransfer

/-! # Root orbit lengths and nonstandard scales in a norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor Nonstandard
universe u

/-- Ratios of divisors of twice the length of a single pinned root orbit.
This includes products of powers of two and the length with exponents in
`{-1, 0, 1}`. -/
def OrbitScale {K : Type u} [Field K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ) (q : ℚ) : Prop :=
  ∃ (i : N.P.rootIndex) (a b : ℕ), a ∣ 2 * (twistOrbit N i).card ∧
    b ∣ 2 * (twistOrbit N i).card ∧ q = (a : ℚ) / (b : ℚ)

/-- The prime-to-`p` torus order condition of `TwistRootStatement` suffices
for the positive unit tests of §4.10 on the indicated scales. -/
def OrbitScaleStatement : Prop :=
  ∀ {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ),
    (∀ i, 0 < (twistOrbit N i).card ∧
      (twistOrbit N i).card ∣ orderOf (Aut.of N.a.torusIso)) ∧
    ∀ p : ℕ, p.Prime → 2 < p → p.Coprime (orderOf (Aut.of N.a.torusIso)) →
      ∀ q, OrbitScale N q → 0 < q ∧ RatPrimeUnit p q ∧ RatPrimeUnit p q⁻¹

end Langlands.Endoscopy.Transfer.UnitLemma

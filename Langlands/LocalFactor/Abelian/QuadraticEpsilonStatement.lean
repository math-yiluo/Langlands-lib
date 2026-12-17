import Langlands.Theta.WeilIndex.OneDimensional
import Langlands.LocalFactor.Abelian.Padic

/-! # The central Tate epsilon factor of a quadratic character -/

namespace Langlands.LocalFactor.PadicAbelian
open HarmonicAnalysis LocalClassField Theta

/-- AGIKMS D.5, p. 190, with the Tate epsilon expression for a self-dual Haar
    measure. This includes the trivial quadratic character. -/
def QuadraticEpsilonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar T ψ)
      (a : F.Carrierˣ) (χ : Quasicharacter F.Carrier),
      (∀ x : F.Carrierˣ, (χ x : ℂ) = ((hilbertSymbol F.Carrier a x : ℤ) : ℂ)) →
      langlandsEpsilonAtSelfDual T χ ψ μ (1 / 2) =
        weilIndexOne ψ / weilIndexOne (ψ.scale a)

end Langlands.LocalFactor.PadicAbelian

import Langlands.BaseChange.NonellipticCoefficientWeylReduction
import Langlands.BaseChange.SquareIntegrableCoefficientConstantTerm
import Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing
import Langlands.Representation.MatrixCoefficient.LawsProof

/-! # Nonelliptic vanishing for a square-integrable coefficient -/

noncomputable section

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The Selberg principle for the conjugate coefficient `g ↦ conj ℓ(π(g) v)`: its inner
integrals in the ordinary Weyl formula vanish at every regular nonelliptic torus point. -/
theorem squareIntegrableCoefficientNonellipticOrbitalVanishing.{u, uV} :
    SquareIntegrableCoefficientNonellipticOrbitalVanishingStatement.{u, uV} := by
  intro F _ _ _ _ _ n hn G mG bG μG _ V _ _ π hπ _ v ℓ T μT _ _ ν hν t ht
  have hmG : mG = borel G := bG.measurable_eq
  subst mG
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let f (g : G) := star (ℓ.val (π g v))
  have hf : Measurable f :=
    (matrixCoefficient_isLocallyConstant π ℓ.val v (hπ.isAdmissible.1 v)).continuous.star.measurable
  have hct := squareIntegrableCoefficientConstantTerm F n hn π hπ v ℓ
  have hcz : OrbitalIntegralsVanishOffElliptic μG f :=
    twoBlockConstantTermOrbitalVanishing F n hn μG f hf (by
      intro B hB μU hμU x y
      have hzero := (hct B (by omega) μU hμU).2 x y
      let c (w : B.unipotentSubgroup F) := ℓ.val (π (x * w.val * y) v)
      change (∫ w, c w ∂μU) = 0 at hzero
      calc
        (∫ w, star (c w) ∂μU) = star (∫ w, c w ∂μU) := integral_conj (f := c)
        _ = 0 := by rw [hzero, star_zero])
  exact WeylTorus.integral_ordinaryOrbitMap_eq_zero_of_orbitalIntegralsVanishOffElliptic
    hcz T t ht μT ν hν

/-- The nonelliptic part of the integrable quotient pairing has integral zero. -/
theorem squareIntegrableCoefficientNonellipticVanishing.{u, uV} :
    SquareIntegrableCoefficientNonellipticVanishingStatement.{u, uV} :=
  squareIntegrableCoefficientNonellipticWeylReduction
    squareIntegrableCoefficientNonellipticOrbitalVanishing

end Langlands.BaseChange

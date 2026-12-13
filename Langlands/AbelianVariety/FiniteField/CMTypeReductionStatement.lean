import Langlands.AbelianVariety.FiniteField.HondaTateStatement
import Langlands.Shimura.Unitary.HarrisCMTypePrimes

/-! # Reduction of a prescribed CM type and the Shimura–Taniyama formula -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain

namespace Langlands.AbelianVariety

/-- The Frobenius consequence of Tate's Lemmas 4 and 5, including all positive
extension degrees. The count above each prime uses the given CM type. -/
def CMTypeReductionStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L]
    (p : ℕ) [Fact p.Prime] (θ : ℂ ≃+* PadicAlgCl p) (Φ : Global.CMType L),
    ∃ (b : ℕ) (π : L), 0 < b ∧ IsIntegral ℤ π ∧
      (∀ σ : L →+* ℂ, IsWeilQNumber (p ^ b) (σ π)) ∧
      (∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
        (w.valuation L π) ^ (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) =
          (w.valuation L ((p : L) ^ b)) ^
            Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ Shimura.harrisPrime p θ.toRingHom σ = w}) ∧
      ∀ m : ℕ, 0 < m → ∃ (K : Type) (_ : Field K) (_ : Finite K),
        Nat.card K = p ^ (b * m) ∧
        ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (_ : IsAbelianVariety A),
          minpoly ℚ (frobenius0 A) = minpoly ℚ (π ^ m)

end Langlands.AbelianVariety

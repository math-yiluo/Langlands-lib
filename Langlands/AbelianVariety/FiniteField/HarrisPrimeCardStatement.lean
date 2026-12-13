import Langlands.Shimura.Unitary.HarrisCMTypePrimes

/-! # The number of embeddings inducing a given prime -/

open NumberField IsDedekindDomain Langlands.Shimura

namespace Langlands.AbelianVariety

/-- The fibre of the prime map has size equal to the local degree, including ramification. -/
def HarrisPrimeCardStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime]
    (θ : ℂ →+* PadicAlgCl p) (w : HeightOneSpectrum (𝓞 L)), (p : 𝓞 L) ∈ w.asIdeal →
    Nat.card {σ : L →+* ℂ // harrisPrime p θ σ = w} =
      w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ

end Langlands.AbelianVariety

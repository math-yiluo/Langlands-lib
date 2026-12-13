import Langlands.Shimura.Unitary.HarrisCMTypePrimes

/-! # CM types with prescribed counts at the primes above a rational prime -/

open Langlands.Shimura NumberField IsDedekindDomain

namespace Langlands.AbelianVariety

/-- The embedding counts of a CM type can be prescribed subject to the
complementarity relation at conjugate primes. -/
def CMTypeCountsStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (p : ℕ) [Fact p.Prime]
    (θ : ℂ →+* PadicAlgCl p) (n : HeightOneSpectrum (𝓞 L) → ℕ),
    (∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
      n w + n (conjPrime w) = Nat.card {σ : L →+* ℂ // harrisPrime p θ σ = w}) →
    ∃ Φ : Langlands.Global.CMType L, ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
      Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧ harrisPrime p θ σ = w} = n w

end Langlands.AbelianVariety

import Langlands.Ngo.LinearSpringer.SpectralOrder

/-! # Truncations of the normalization of the spectral order -/

noncomputable section

universe u

namespace Langlands.Ngo.LinearSpringer

variable {K : Type u} [Field K]

/-- The ideal `t^N B♭` of the normalization `B♭` of the spectral order. -/
def powerIdeal (P : Polynomial (PowerSeries K)) (N : ℕ) : Ideal (normalization P) :=
  Ideal.span {algebraMap (PowerSeries K) (normalization P) (PowerSeries.X ^ N)}

/-- The finite algebra `B♭ / t^N B♭`. -/
abbrev truncatedNormalization (P : Polynomial (PowerSeries K)) (N : ℕ) :=
  normalization P ⧸ powerIdeal P N

/-- The image of the order `B` in `B♭ / t^N B♭`. -/
def truncatedOrder (P : Polynomial (PowerSeries K)) (hP : P.Monic) (N : ℕ) :
    Subalgebra (PowerSeries K) (truncatedNormalization P N) :=
  ((Ideal.Quotient.mkₐ (PowerSeries K) (powerIdeal P N)).comp
    (orderToNormalization P hP)).range

end Langlands.Ngo.LinearSpringer

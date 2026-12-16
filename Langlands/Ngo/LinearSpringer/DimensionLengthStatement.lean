import Langlands.Ngo.LinearSpringer.TruncatedNormalization
import Mathlib.RingTheory.Length

/-! # The local Picard group of a linear Springer fibre through finite unit groups -/

universe u

namespace Langlands.Ngo.LinearSpringer

/-- For a monic `P` of positive degree with separable generic fibre, some `t^N B♭` lies in the
order `B`. For every such `N`, the length of `B♭/t^N B♭` over `K[[t]]` exceeds the length of
the image of `B` by `δ`, and reduction modulo `t^N B♭` maps the units of `B♭` onto the units of
`B♭/t^N B♭`; a unit of `B♭` reduces to a unit of the image of `B` exactly when it is a unit of
`B`. Hence `(B♭)ˣ/Bˣ` is the quotient of the two finite unit groups. -/
def DimensionLengthStatement : Prop :=
  ∀ {k : Type u} [Field k] (P : Polynomial (PowerSeries k)) (hP : P.Monic),
    0 < P.natDegree → (genericPolynomial P).Separable →
    (∃ N : ℕ, ∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range) ∧
    ∀ N : ℕ, (∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range) →
      IsFiniteLength (PowerSeries k) (truncatedNormalization P N) ∧
      Module.length (PowerSeries k) (truncatedNormalization P N) =
        Module.length (PowerSeries k) (truncatedOrder P hP N) + (delta P hP : ℕ∞) ∧
      Function.Surjective (Units.map (Ideal.Quotient.mk (powerIdeal P N) :
        normalization P →* truncatedNormalization P N)) ∧
      ∀ u : (normalization P)ˣ,
        (∃ a : (truncatedOrder P hP N)ˣ,
            Units.map ((truncatedOrder P hP N).val :
                truncatedOrder P hP N →* truncatedNormalization P N) a =
              Units.map (Ideal.Quotient.mk (powerIdeal P N) :
                normalization P →* truncatedNormalization P N) u) ↔
          ∃ b : (B P)ˣ, Units.map (orderToNormalization P hP : B P →* normalization P) b = u

end Langlands.Ngo.LinearSpringer

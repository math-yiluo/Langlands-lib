import Langlands.BushnellKutzko.PositiveDepthTypeHeckeInvertibilityReduction
import Langlands.BushnellKutzko.PositiveDepthTypeIntertwiningDimensionProof
import Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationProof

/-! # Injectivity of the Hecke operators of a simple type of kind (a): proof -/

namespace Langlands.BushnellKutzko

universe uF uρ uπ

/-- **Consequence of BK93 (5.6.6).** For a simple type `(J, ρ)` of kind (a) in `GL_n(F)`, every
`x ∈ GL_n(F)` with image in `B_β^×`, every nonzero `Θ ∈ I_x(ρ)` and every smooth complex
representation `π` of `GL_n(F)`, the Hecke operator `typeHeckeMean ρ π x Θ` is injective on
`Hom_J(ρ, π)`. The dimension bound and the factorization of the intertwining double cosets give
invertibility of the single-double-coset Hecke kernels, which gives injectivity. -/
theorem positiveDepthTypeHeckeInjectivity :
    PositiveDepthTypeHeckeInjectivityStatement.{uF, uρ, uπ} :=
  positiveDepthTypeHeckeInjectivityReduction
    (positiveDepthTypeHeckeInvertibilityReduction positiveDepthTypeIntertwiningDimension
      positiveDepthTypeHeckeFactorization)

end Langlands.BushnellKutzko

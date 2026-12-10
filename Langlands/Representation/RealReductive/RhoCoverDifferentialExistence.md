# Differentiating a continuous character on the ρ-cover

Let `R` satisfy `R.IsConnectedRealPoints`, let `𝔥` be a θ-stable Cartan
subalgebra, and let `P` satisfy `R.IsCartanPositiveSystem 𝔥 P`.
`exists_isRhoCoverDifferential` constructs a differential of every
continuous character of the ρ-cover attached to `P`. The map `rhoCoverExp`
sends each `Y ∈ 𝔥 ∩ ⁰𝔤` to the pair `(exp Y, exp(ρ(Y)))` in the cover.

The map given by these pairs sends addition to multiplication. Composing with
the character gives a continuous multiplicative function on the additive
Cartan subspace. The covering map `exp` from `ℂ` to `ℂ ∖ {0}` gives a continuous
logarithm vanishing at zero because the Cartan subspace is contractible.
Uniqueness of lifts applied to the product of two copies of that subspace
shows that the logarithm is additive. Its continuity makes it real-linear.
The proof extends this linear map to `𝔥` by choosing a linear left inverse to
`cartanZeroToCartan`. Multiplicativity of the character then gives the
differential identity along every translated exponential curve.

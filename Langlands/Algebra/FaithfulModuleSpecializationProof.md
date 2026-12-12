# Proof of nilpotence after specialization

`Langlands.faithfulModuleSpecialization` proves
`Langlands.FaithfulModuleSpecializationStatement`. It applies Mathlib's
finite-module Cayley–Hamilton theorem to the action of `a ^ n` on `J`.
Injectivity of the action on `J` gives the same polynomial identity in
`A`, and functoriality of polynomial evaluation gives the resulting
identity in `End_C(V)`.

The proof expands the latter evaluation and splits off the term of
highest degree. Each lower coefficient belongs to a positive power of
`I` and hence lies in `I`. Each corresponding endomorphism vanishes by
the scalar annihilation hypothesis. The leading coefficient is `1`, so
the action of `a` raised to `n` times the degree is zero.

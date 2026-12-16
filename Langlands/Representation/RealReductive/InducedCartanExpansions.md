# Cartan expansions for induction with zero split exponent

Assume `IsConnectedRealPoints` and that the ambient norm-one subgroup is
full. For basic inducing data with split exponent zero, take regular character
functions for the inducing representation and its normalized induction,
with trivial ambient split character. Assume the normalized inducing
character has exponential germs on all theta-stable Cartans of the zero
Levi with infinitesimal character $\xi$, and that $\xi$ induces $\chi$ in
the sense of `InducesCartanCharacter`.

Then `hasPolynomialCartanExpansions_of_induction_zero` gives simple Cartan
expansions with character $\chi$ and a polynomial bound on the absolute
Weyl normalization of the induced character.

The argument uses the finite family in `CartanInducingSum`.
`inducingTermChart` is one summand evaluated along the translated
exponential of the Cartan. Conjugation by the corresponding compact
element carries the Cartan into the Levi. At the regular base point,
`exists_cartanLeviSplitting` supplies a Cartan of the zero Levi, and
`zeroLeviPart_mul_cartanSlice` identifies the change in the zero Levi
component along the chart. Since the split exponent is zero, the inducing
term is exactly the pullback of the normalized zero Levi character.
`InducesCartanCharacter.zero` and `RepresentsCartanCharacter.conj` identify
the infinitesimal character of the pulled back exponents.

The resulting exponential germs add, and the pointwise character identity
holds near the base point by openness of the regular locus.
`hasSimpleCartanExpansions_of_exponentialGerm` turns the absolute Weyl
normalization into the Cartan numerator expansion. For the growth estimate,
`isFiniteTemperedCharacterSum_of_basic` and the polynomial Weyl bound for
such sums apply separately.

# The finite Weyl character formula for compact types

`compactKTypeWeylNumerator` proves `CompactKTypeWeylNumeratorStatement`.
The source is N. R. Wallach, *Real Reductive Groups I* (1988), §1.7.5,
pp. 38–39 and §§2.5.2–4, pp. 65–67, especially the theorem on p. 67.
The compact group is the maximal compact subgroup. Removing the leading
exponential of $ρ_C$ from the denominator translates the alternation law
by $ρ_C$ without requiring that this half sum integrate to a character.

For a connected ambient group, irreducibility of the compact type implies
irreducibility of its differential by `IsKTypeDifferential.irreducible_lie`. Choose
a finite basis of differential weight vectors. The coefficient function
is that of the formal character of this basis multiplied by the product
of $1-e^{-α}$ over the compact positive roots. It has finite support by
construction. Weight integrality and closure of analytically integral
forms under subtraction of roots give the claimed support restriction.
The Casimir and ordered PBW arguments of `compactNumerator_dominant` give
the dominant coefficients. Equality of reflected weight multiplicities
and `compactNumerator_reflect` give shifted alternation.
`compactNumerator_trace` evaluates the same product at all Cartan
exponentials, including singular ones. No distribution formula is used.

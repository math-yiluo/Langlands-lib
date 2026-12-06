# Refining a twisted normalized induction

Suppose each outer inducing representation is isomorphic to the normalized
product of a list of inner representations with real determinant exponents.
Twisting an outer representation by \(|\det|^{s_i}\) adds \(s_i\) to each
inner exponent. Induction in stages then gives an equivalence with the normalized
induction of the consecutive list of all inner factors. These are the inducing
spaces in the refinement step of Mœglin–Waldspurger, §I.10, p. 639.

`shiftedBlockInducedEquiv` twists the given isomorphism, then uses
`normalizedProductDeterminantTwistEquiv` to restrict the common determinant
character to the inner Levi. The composition of twists on each inner factor is
the twist by the sum of the exponents by `determinantComplexPower_add`.
`refinementSourceEquiv` applies normalized product induction to these block
equivalences and composes with `flattenProductInduction`.
The flattened twisted family is definitionally the family obtained by twisting
each flattened factor at its shifted parameter.

`refinementSourceEquiv_eval` identifies evaluation in the flattened model with
postcomposition by `refinementCoefficientEval`. That map applies the fixed
block isomorphisms, evaluates the inner functions at the identity, and
regroups the coefficients in flattened order. The extra determinant
characters take the value one at the identity, so the coefficient map is
independent of the unramified parameter.

[Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989)](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)

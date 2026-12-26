# Proof of the reduction to parameter comparison

`chiVariation` proves [ChiVariationStatement](ChiVariation.md). For the second term, [restrictedRoots](RestrictedRootsProof.md) gives the exact multiplier $M_x$ for the selected orbits at each match.

For the third term, `parametersSubmonoid` puts continuous Weil cycles of the parameter complex in a submonoid. For any fixed geometric cycle, the pairing on this submonoid is a monoid homomorphism by bilinearity. Its value at the identity follows by cancelling in the equation for the product of two identity cycles.

In `endpoint_value` the weighted product of the individual orbit parameters therefore remains a cycle. Naturality moves the pairing to the point and parameter complexes. The point is fixed by the Galois action by its cycle equation. The homomorphism takes the weighted product to the product of the corresponding powers of the character values. The given norm and character laws identify this with $M_x$.

`change_III` uses the comparison $A'C_y=AC_x\partial u$ to apply invariance under a boundary and then bilinearity on each side. The equality is

$$
 \langle V,A'\rangle M_y=\langle V,A\rangle M_x.
$$

Dividing gives $M_x/M_y$, just as for the ratio of the second terms. `signs` cancels these multipliers using the opposite exponents in each of the two corrected formulas. The discriminant ratios stay fixed, and the equations defining absolute factors are the same. Giving II and III the same positive exponent instead multiplies their changes, so the uncorrected quotient is the square of $M_x/M_y$. Testing whether the quotient equals one gives the final equivalence.

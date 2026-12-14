# Shifted alternation and the compact Weyl orbit

Write $C$ for the compact positive roots and $r=\rho_C$. The action
`compactShiftedWeyl` is $s\cdot\mu=s(\mu+r)-r$. For a compact dominant
integral weight $\nu$, its orbit map is injective. Indeed, the Weyl
difference lemma writes the difference from a translate as a sum of compact
positive roots, with a nonempty list for any nonidentity class. Evaluation
of imaginary parts at a chamber point detects every such nonempty sum.

Suppose a complex coefficient function changes sign under the shifted simple
reflections. At an analytically integral weight this gives the determinant
law under the whole compact Weyl quotient, by simple reflection induction.
The weight translated before subtracting $r$ is purely imaginary, as follows
from integrality of the weight and of $2r$. Thus actual Weyl reflection
classes act on it by the coroot reflection formula.

If the nonzero coefficients have integral weights, maximize the chamber
functional over the finite shifted orbit of any nonzero coefficient. The
coefficient at a maximum is nonzero by the sign law. As in the compact
numerator denominator calculation, a negative shifted simple coroot value
would increase the functional after reflection. A zero value would force
the coefficient to equal its negative. Each value is therefore strictly
positive. Since the contribution from $r$ is one, integrality makes the
unshifted simple coroot values nonnegative, giving dominance.

The theorem `eq_signed_compactShiftedWeyl_sum` applies this to an element of
the complex group algebra. Assume there is a unique dominant integral weight
with nonzero coefficient and its coefficient is one. Every nonzero
coefficient then belongs to that shifted orbit. Injectivity and the sign law
identify the coefficient at each orbit point with the sign of its unique
Weyl class. This proves equality with the signed orbit sum.

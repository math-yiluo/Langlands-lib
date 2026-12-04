# Zeta data of absolutely cuspidal representations of a non-split simple algebra

The theorem `nonsplitAbsolutelyCuspidalZetaData` proves
`Langlands.GodementJacquet.SimpleAlgebra.NonsplitAbsolutelyCuspidalZetaDataStatement`.
The measure in the conclusion is a regular additive Haar measure on the algebra,
and all Fourier transforms use that same measure and the supplied nontrivial
unitary additive character. The proof works in the module topology of the
central simple algebra and uses the Borel σ-algebras.

Absolute cuspidality gives vanishing near each nonzero singular element.
Normalizing by a coordinate of maximal absolute value places the support of
a coefficient in the scalar saturation of a compact set of units. Scalar
covariance under a uniformizer and constancy of an additive test near zero
give a geometric recurrence. The finite difference of the test is supported
on a compact set of units after multiplication by the coefficient. This
gives rational continuations and common half-plane bounds for the ordinary
and inverse coefficients. In the unshifted exponent `u`, the ordinary integral at `u`
and the inverse coefficient integral at `n-u` converge on the common strip
`a < Re(u) < a + n`.

On the strip, additive Haar coordinates identify the zeta integrals with
Mellin integrals on the units. Fourier exchange and absolute integrability
of the product kernels give the exchange identity for the two weak zeta
actions. The normalized compact open subgroup tests and admissible Schur's
lemma give a common scalar relating the two actions at each exponent.
Pairing the endomorphisms gives the integral equality for elementary smooth
coefficients. Linearity and the common convergence bounds extend it to
their span.

For a normalized reference test and coefficient, the integral is one at
every exponent, for both the ordinary and the inverse coefficient. Take a
nonzero vector, scale a smooth dual functional to take value one on it,
and use a compact open subgroup fixing the vector with reduced norm order
zero. Surjectivity of the Schwartz–Bruhat Fourier transform gives a test
whose transformed integral for this inverse coefficient is one. The strip
identity for that test forces the common scalar to be nonzero.

The gamma factor is the rational continuation of the transformed reference
pair, composed with `X ↦ q⁻¹/X`. The shift `(n-1)/2` changes `n-u` into the
parameter `1-s`, so that this substitution evaluates at the reflected
spectral point. The normalized reference pair identifies this rational
factor with the strip scalar. The strip contains infinitely many distinct
real spectral points, so equality there gives the rational identity for
every pair of continuations. Evaluating where the three denominators are
nonzero gives `GammaFunctionalEquation q 1 0`.

## Source

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, Theorem 3.3 and §§4–5. The proof uses the
exchange and scalar comparison in Propositions 4.4–4.5 and 5.6–5.8 and the
common-strip argument of Proposition 5.10. The formal proof obtains the
compact scalar support directly from the idempotent cuspidality condition.

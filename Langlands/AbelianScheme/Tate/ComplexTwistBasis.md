# The exponential basis of the complex Tate twist

For either sign \(\varepsilon\), `complexExponentialGenerator` has value
\(\exp(2\pi i\varepsilon/n)\) at each positive order \(n\). The divisibility
transition is the power \(m/n\), so the exponential identity gives
compatibility. Primitivity gives the finite linear equivalence from
\(\mathbb Z/n\mathbb Z\) onto the actual roots at order \(n\).

`complexExponentialIntegralBasis` sends \(1\) to this generator. Its
inverse takes the unique exponent of each finite value. Compatibility
of these exponents gives the actual profinite integer. Applying
`finiteAdeleBasisOf` rationalizes this integral basis with the
Library's finite-adele scalar comparison.

In Milne’s ℓ-adic Weil-pairing formula, the compatible roots
\(\xi_r = \exp(2\pi i/\ell^r)\) are raised to minus the Riemann form.
Equivalently, the inverse roots are raised to the Riemann form. The two
signs here extend those choices to every positive order. See J. S. Milne,
*Abelian Varieties* (1986, author revision 2022), §16, Example 16.3,
printed pp. 30–31. The Lean proof uses Mathlib's primitivity result
`Complex.isPrimitiveRoot_exp_of_isCoprime`.

# Laurent polynomials for the reciprocal root Euler factors

Fix a nonarchimedean local field, a uniformizing element \(\varpi\), a
central cocycle with the Kazhdan–Patterson torus pairing, and a continuous
genuine inducing datum. The coefficient group is killed by \(n\), and the
power section sends a diagonal tuple to the lift of its \(n\)-th power.
The actual parameter-\(c\) cocycle from the Steinberg pushout supplies
the diagonal pairing hypothesis.

For the root \((i,j)\), write \(\chi=\omega_{ij}^n\) for the corresponding
root power character. At the diagonal parameter \(z\), the twist changes
\(\chi\) by the unramified field character with value \(z_i^n/z_j^n\) at
\(\varpi\). Indeed, the projected diagonal tuple on the power section
has \(x^n\) and \(x^{-n}\) in the two coroot positions. Evaluation of the
diagonal twist on it gives this character of \(x\). Its restriction to
integral units is trivial, so the twist preserves the test for
unramifiedness of \(\chi\).

The reciprocal Tate factor is therefore the Laurent polynomial
\(1-\chi(\varpi)Z_i^n Z_j^{-n}\) for \(\chi\) unramified, and the constant
polynomial one for \(\chi\) ramified. `kpRootEulerFactorPolynomial_eval`
computes its evaluation using the actual twisted character.
`kpRegularizingPolynomial` multiplies these polynomials over the positive
roots sent to negative roots by the permutation \(w\), with the empty
product equal to one. Its evaluation is the scalar that clears the
standard integral in Proposition I.2.3(b).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §I.2, p. 62 (PDF p. 29), for the twists, root characters and
local Euler factors, and Proposition I.2.3(b), p. 63 (PDF p. 30), for the
product of reciprocal factors. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

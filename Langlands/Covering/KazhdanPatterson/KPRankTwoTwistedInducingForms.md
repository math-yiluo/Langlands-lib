# Scattering on a fixed twisted inducing form

`TwistedInducedForm` means a product $T_\omega u$ of an automorphic twist
and a square-integrable induced form. This definition keeps track of the
square-integrable form to which the existing scattering expansion applies.
In particular, continuity of the twisted function follows directly from
continuity of the two factors.

`StandardExpansion.convolution_sq` uses the finite expansion of the
convolution in the submodule of square-integrable induced forms. When the
initial vector is $T_\omega v$, `StandardExpansion.twisted_input` then gives
`TwistedInducedForm` for $I(\lambda,T_\omega f)v$ at each fixed $\lambda$.
Indeed this is the inverse character times the original convolution.

For a standard parabolic with a self-Weyl conjugation,
`TwistedInducedForm.scattering` gives a finite expansion in twisted inducing
forms. Its coefficients are meromorphic with a domain of holomorphy
containing all imaginary parameters. The proof applies
`intertwiningSquareIntegrableExpansion` and `intertwiningIntegrability` to
$u$, takes a common threshold, and converts it to standard root inequalities
by `standardThreshold`. In that chamber, the integral for $T_\omega u$ is
absolutely convergent, since its integrand at $g$ is the original integrand
multiplied by $\omega(g)$. The same factor multiplies the normalized
intertwining operator, so each output form acquires the same twist and the
scalar coefficients are unchanged.

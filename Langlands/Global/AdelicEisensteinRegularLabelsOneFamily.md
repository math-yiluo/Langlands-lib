# Regular exponent labels for arbitrary inducing data in one standard family

`EisensteinRegularLabelsOneFamilyStatement` derives regular-parameter
affine labels from the automorphic exponent decomposition and the
sign criterion for square-integrable inducing data. It accepts an
arbitrary inducing presentation and maximal Iwasawa compact. The
conclusion gives a standard target family with a common bound on label
counts and polynomial degrees over its indices. The Eisenstein series
is continuous for sufficiently regular parameters. Each label is
affine in the source parameter, and its value on a dominant positive
split point at imaginary parameters is bounded in norm by the target
half modulus.

`eisensteinRegularLabelsOneFamily` uses standardization with
square-integrable cutoffs and the signed inducing expansion for each
cutoff. The source restriction is complex linear and commutes with
the imaginary parameter map. The label slopes are composed with this
restriction and the offsets are retained. The finite family uses the
sum of its label count bounds and the maximum of its degree bounds.
Above a common threshold the comparison series are continuous and
rationally invariant. These properties allow the finite combination
to pass through each compact radical average. Right translation
commutes with the split shift, and the scalar coefficients at a
fixed parameter preserve the polynomial orbit degree.

The fixed-family affine labels use Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series*, Proposition 4,
(13) and Lemma 6, printed pp. 321–322. The comparison uses the
defining sum in Bernstein–Lapid, *On the meromorphic continuation
of Eisenstein series*, §2.2, printed p. 191, equation (2.1) and the
statement of absolute and locally uniform convergence immediately
after it.

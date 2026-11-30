# Automorphism covariance of the split-stage quotient integral

Let \(r:G\to L\) be a split retraction with section \(s\). An
automorphism \(\alpha\) of \(G\) preserving the two stages and
commuting with \(r\) restricts to the intermediate kernel. Its action
on that kernel preserves the intersection with the inducing subgroup.
The coefficient intertwiner restricts to the intersection because
all subgroup inclusions carry the same ambient element.

`splitStagesKernelSlice_eval_transport` evaluates the transported
section at \(\alpha(n)s(\alpha_L(l))=\alpha(ns(l))\). The value there
is the original section's value at \(ns(l)\) followed by the
coefficient map. In `splitStagesKernelQuotient_measurePreserving`,
the automorphism on the kernel inherits the period of \(\alpha\), so
it preserves the compatible quotient measure.
`splitStagesKernelSlice_integral_transport` uses measure preservation
and `compactCoinvariantIntegral_transport` to commute the coefficient
map with the kernel integral. For a compact section representing a
coinvariant class, `splitStagesCompactEquiv_eval_mk_transport` applies
this equality to the two evaluations of the assembled comparison
using `splitStagesCompactEquiv_eval_mk_integral`.

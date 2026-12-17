# The derivative on finite twisted characters

For positive $d$ and $m\geq 0$, `SymmetricBlocks.finiteDerivative` is a
complex linear map from the span of twisted irreducible characters of
$\mathrm{GL}_{d+m+d}(E)$ to the corresponding span for $\mathrm{GL}_m(E)$.
The selected representation of $\mathrm{GL}_d(E)$ is admissible and
irreducible. Its partner on the last block is its pinned transform, with
the flip on the tensor product of the two outer factors. The input measure
is Haar. The output measure is left invariant and finite on compact sets.

This implements the one-step character interpretation in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3.
`finiteCharacter` uses finite-length admissibility for general linear groups
and the stable series expansion to put the twisted trace of an actual
finite-length representation in the domain. By `JacquetOperator.onFinite`,
the first part of the linear operator computes the normalized Jacquet trace.
Applying the selector proves `characterDerivative_finite`, and restricting
to the two spans yields `finiteDerivative_character`. In particular the
answer depends only on the input character. `finiteDerivative_independent`
uses equality on the span to eliminate the auxiliary Haar measure on the
product Levi.

Two further formulas concern the actual selected distribution.
`derivative_source_series` sums the derivatives of the fixed occurrences
in any stable series of the **input** representation. `derivative_shortExact`
proves additivity for equivariant short exact sequences. Both follow by
applying the same linear selector to the corresponding Jacquet trace formulas.

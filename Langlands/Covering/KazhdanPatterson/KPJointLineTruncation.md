# Spectral correction from a single truncated pairing

Let $I$ be a countable index set with measurable singletons and use counting
measure times Lebesgue measure on $I\times\mathbb R$. For cutoffs $D_R$ in
a space with an s-finite measure, `lineRowTruncation` integrates the mixed
product $p$ on $D_R$ and adds the integral of a fixed product $q$ on the
complement. This is the decomposition used when the truncated vectors agree
with the original ones inside the cutoff and with fixed remainders outside.
The two integrals already include the normalization of the pairing.

Assume absolute integrability of $p$ on each cutoff times the parameter
space and of $q$ on the full product. Fubini and the counting measure
formula give `SeriesIntegrable` for the truncated pairing. If the omitted
volume tends to zero, the contribution of $q$ after weighting by any word
on unitary lines tends to zero. Indeed, integrating the weighted product
first in the spectral variables yields a fixed integrable function on the
original space. Absolute continuity of the integral suffices for the
complementary sets.

`spectralAsymptotic_of_lineTruncation` assumes the large-radius
Maass–Selberg formula for this unweighted truncation. Its three terms are
$2R a_i(t)$, $b_i(t)$ and $\pi$ times `pairedPole` for $c_i,d_i$ at
$R/\pi$. Equality may hold almost everywhere in the real parameter. The
crossed coefficients must satisfy `IsPoleNumerator` and agree at zero.
The proof takes the right side as a representative, transfers absolute
integrability, and applies `DiagonalExpansion.lineAsymptotic` with divisor
one. This produces a common family of line densities after removing the
fixed term $\pi\sum_i w_l(i,0)c_i(0)$, where $w_l$ is the word weight.
`weylAtom_correction` restricts the sum to the support of $c_i(0)$, on
which `IsHeckePair` is assumed, and applies `SpectralCorrection.fixed`.
Adding back this term gives `SpectralAsymptotic` with zero prescribed
discrete trace. The Maass–Selberg formula itself is an input to this
argument.

# Compact averages and the Weyl integral

AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, describes the passage from principal series to a subrepresentation using multiplicativity. `WeylLift.Projection.test` gives an integral calculation for the operator part of this passage. It allows the inducing map to be defined on smooth vectors without extending it to a bounded map on Hilbert completions.

Suppose the two Weyl integrals use the same representative $w$. A `Projection` maps classes of target radical elements to classes of those same elements for the finer parabolics. Assume the map carries the first measure to the second. Let $m(k)$ vary continuously in the part of the target zero Levi inside the maximal compact subgroup. For sections $F,H$ of the original and refined inductions suppose
$$
 L(F(g))=\int t(k)\bigl(H(gw^{-1}m(k)w)\bigr)\,d\rho(k).
$$
Here $L$ is a continuous linear form, and $t$ is a continuous family of continuous linear forms with integrable norm. For instance such an identity can describe a compact coefficient of an inducing embedding. The result for Weyl integrals $J,T$ is
$$
 L((JF)(g))=\int t(k)\bigl((TH)(g m(k))\bigr)\,d\rho(k).
$$

The conjugation law `MeasureLaw.conj` at split coordinate zero gives Jacobian one for $n\mapsto m(k)^{-1} n m(k)$. Composing with the projection gives a measure preserving substitution for each $k$. On representatives, the new argument of $H$ is $g n^{-1} w (w^{-1}m(k)w)$. The resulting integrand is jointly continuous by passage through the open quotient map, even though the substitutions were chosen separately for each $k$. Before substitution its norm is bounded by $\|t(k)\|$ times the compact kernel norm of the translate of $H$ by $g^{-1}$. Unitarity of the refined inducing representation and integrability of its scalar weight supply the second integrable factor. `integrate_change` uses these bounds after substitution, applies Fubini, and leaves the original test identity under the $n$ integral. The hypotheses include absolute integral realizations. The result does not assert the existence of an embedding or that the tests separate vectors.

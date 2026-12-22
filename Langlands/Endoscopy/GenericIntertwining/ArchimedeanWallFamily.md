# The regular domain of a normalized wall family

Let \(a\) continue a Weyl integral with unitary inducing data and
height image in \(\mathbb R H\), where \(H\ne0\). Let \(c\) be
meromorphic at every point of \(\mathbb C\). Write \(J\) for
`a.saturatedValue`, \(U_H\) for its saturated regular domain and
\(\pi(t)=t(H)\). Assume that \(U\) regularizes \(c(\pi(t))J(t)\)
in the sense of `Wall.Regularizes`. In particular the prescribed values
on imaginary fibers are smooth-continuous isometries and all flat
Hilbert tests of \(U\) are analytic there.

`normalizedDomain` is the union of
\[
   U_H\cap\{t:c\text{ is analytic at }\pi(t)\}
   \quad\text{and}\quad \{t:\operatorname{Re}\pi(t)=0\}.
\]
This set is open. Indeed, choose an admissible affine section of
\(\pi\). Near any imaginary coordinate, on a punctured neighborhood,
the section lands in the original regular domain and the scalar is
analytic. By saturation this holds for the whole inverse image of that
punctured neighborhood. The central fiber is included by definition.

`normalized_eq_scaled` identifies the regularization with the scalar
product on the ordinary product domain by taking transverse limits.
`meromorphic_normalized` then extends the local clearing identities to
the enlarged domain. Holomorphy of each Hilbert test follows from the
product on the old domain and the regularization on the imaginary
fibers. `continuous_normalized` proves smooth continuity of each
operator. This lets `meromorphic_smooth_normalized` apply the expansion
of smooth tests in Hilbert tests of derivative words, giving
meromorphy for all continuous smooth dual tests on the same domain.
Both results allow every smooth input.

`normalizedFamily` packages the operator for the meromorphic product
calculus. `normalizedFamily_agrees` compares it to the scalar multiple
of the original continuation on their common regular domain.
`regularAt_normalizedFamily` supplies the specialization criterion at
every imaginary wall coordinate. These results use the given
regularization and do not construct a Plancherel identity.

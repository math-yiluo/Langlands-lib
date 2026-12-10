# Haar restriction and counting measure on a discrete quotient

For an open embedding \(j:K\to G\) of groups, the Borel Haar measure
\(\mu_G\) pulls back by restriction to \(j(K)\). The definition
`haarRescaleAtOpenEmbedding` scales \(\mu_G\) by the Haar scalar factor
that identifies this pullback with a prescribed Haar measure \(\mu_K\).
Here \(K\) is a second-countable locally compact Hausdorff topological group,
and multiplication on \(G\) is measurable. The theorem
`comap_haarRescaleAtOpenEmbedding` is the pullback identity. The scalar is
positive, so the rescaled measure is Haar. It inherits right invariance
whenever \(\mu_G\) is right invariant.

Let \(f:G\to D\) be a continuous surjective homomorphism from a
second-countable locally compact Hausdorff topological group to a countable
discrete group. Write \(K=\ker f\) for the open kernel. Use Borel measurable
structures and measures \(\mu_G,\mu_K\) finite on compact sets, with \(\mu_K\)
right invariant and positive on nonempty open sets. If \(\mu_K\) is the
restriction pullback of \(\mu_G\) and \(\nu\) is the Weil quotient measure for
\((\mu_G,\mu_K)\), then `IsCompatible.map_leftQuotientDescendHom_eq_count`
identifies the pushforward of \(\nu\) to \(D\) with counting measure.

The proof uses Haar uniqueness on \(K\) for the rescaling. For the quotient
comparison, the normalizing function formula in
`QuotientNormalizingFunction` computes the mass of the identity coset as
the integral over \(K\) of a function normalized on each coset. The
restriction identity makes this integral one. Right invariance of the Weil
measure gives the same mass for each coset, and the descended map identifies
the cosets bijectively with \(D\).

# Finite averaging of cyclic induction transfer functions

Let \(F\) be a topological field, \(E\) a commutative topological ring,
\(G=\mathrm{GL}_{md}(F)\) and \(H=\mathrm{GL}_m(E)\). A finite group \(J\)
acts by continuous group automorphisms \(\alpha_a\) of \(H\).
Let \(\iota:H\to G\) be a continuous homomorphism, \(\omega:G\to S^1\) a
character, and \(\Delta:H\to\mathbf C\) a transfer factor. For each \(a\),
suppose there is \(x_a\in G\) such that
\(\iota(\alpha_a h)=x_a^{-1}\iota(h)x_a\) and, on the \(\iota\)-regular
locus, \(\Delta(\alpha_a h)=\omega(x_a)\Delta(h)\).
Assume the ordinary orbit maps at points of this locus are closed embeddings.

Let \(f:H\to\mathbf C\) be continuous and compactly supported. Suppose
that \(f\) and \(\phi\) satisfy `AreWeightedTransferMatching` for the given
measures. Then `cyclicInductionFibreAverageMatching` proves that the average
\[
 f_{\mathrm{av}}(h)=|J|^{-1}\sum_{a\in J} f(\alpha_a h)
\]
matches the same \(\phi\). The average is continuous, compactly supported,
and invariant under \(J\). The upper group is locally compact, Hausdorff
and second countable, with a Haar measure. The lower measure is left invariant.

Henniart–Herb, *Automorphic induction for GL(n) (over local nonarchimedean
fields)*, 1995, §4.4, Remark 2 (p. 149), gives the invariance of matching
orbital integrals under the Galois action in the field case. Section 7.5
(p. 166) uses orbital matching over a product of completions. The finite
averaging statement is derived from the same conjugation argument for the
algebra-level matching relation. The normalizer and factor covariance
are hypotheses.

The proof uses the union of the translates of a compact neighborhood
to fix the Haar normalization for every upper automorphism. The upper
centralizer and quotient measures are pushed forward by the automorphism.
The lower centralizer measure is pushed forward by conjugation and the
lower quotient measure by left translation, keeping the measures
associated under \(\iota\). At corresponding quotient points the
weighted orbital integrands differ by \(\omega(x_a)^{-1}\), which cancels
the covariance factor. Conjugation also preserves the condition that
\(\omega\) is trivial on the centralizer. Compact support and the closed
orbit embeddings give the integrability used to integrate the finite
average termwise. Right multiplication permutes the terms and gives
invariance.

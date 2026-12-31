# Signed comparisons with averaged principal tests

`MixedImageFactorsStatement` is a version of the [comparison at every component](MixedAllFactors.md) for the [invariant principal image](MixedPrincipalImage.md). It isolates the use of the stable comparison in [AGIKMS Lemma 4.4.4 and §7.6, step (c)](https://arxiv.org/abs/2410.13504v3).

Fix the transfer system, a duality, a topological field model, infinitesimal data, two keys $y,x$, an additive equivalence of component labels and two functions $\beta,\gamma$ on the source labels. Assume the [comparison theorem](MixedComparison.md), the principal factor theorem on the invariant image and matching transport. Keep `MixedAllFactors.Conditions`, including the determinant twist, supported decomposition and transport, endoscopic Aubert and ECR2 hypotheses and the prescribed virtual character identities.

At each label compare the positive sides with scalar $\beta(s)$ and the negative sides with scalar $\gamma(s)$. On either side one may use the original degree-zero identity or the original principal comparison hypotheses. The additional principal alternative requires

* a scalar of square one, ECR1 at both keys and a signed change of key with the principal Aubert identity,
* a choice of component at the source for which averaging preserves each irreducible character and each averaged connected test has a principal match.

The negative side also allows a co-tempered row with the specified scalar, as in `MixedAllFactors.NegativeInput`.

Then a single [packet comparison](MixedPairing.md) has the specified label equivalence, duality and signs. Its positive and negative scalars are $\beta$ and $\gamma$. For either side, given any change of key presenting its scalar and ECR1 at the target, the cut distribution satisfies the [signed identity](MixedFactorSign.md) for **every** target matching pair. This last implication does not assert the existence of a change of key in the degree-zero or co-tempered alternatives.

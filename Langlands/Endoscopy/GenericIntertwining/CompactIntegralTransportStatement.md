# Transfer of rational compact integrals to a family of parabolics

`CompactIntegralTransportStatement` is a change of group for the p-adic same-Levi integrals used in AGIKMS v3, Proposition 1.7.2 and Appendix A.6. It combines the group comparison of `ParabolicTransport` with the character parametrization of [`Langlands.Representation.Plancherel.UnramifiedOperatorTransport`](../../Representation/Plancherel/UnramifiedOperatorTransport.md). The archimedean setting is separate.

Fix a locally compact nonarchimedean group $H$, a system of parabolics `std`, one Levi $L$ in that system, and an indexed family $\xi$ of positive norm characters on $L$. Assume there is a specified compact open subgroup $K$ giving Iwasawa decompositions for every parabolic in `parabolicsWithLevi std L`.

For **each ordered pair** $D,E$ in that set assume the following data exist.

* A topological group isomorphism $e:H\to G$ carries the two parabolics, their Levi and radicals onto the corresponding subgroups of $P,Q$ in another locally compact nonarchimedean group. The common Levi there is $M$, and $e(K)=K'$.
* A norm family $\eta$ on $M$ has the same common kernel after pullback along $L\to M$ as $\xi$. The two index sets may differ.
* For every admissible finite-length smooth complex representation of $M$ in the given carrier universe, `LeviParabolic.RationalOnCompact` holds for $P,Q,K',\eta$ and some nonzero right invariant Borel measure finite on compact sets on the Weyl quotient at representative $1$. This includes realization by actual weak integrals on a nonempty open set of unramified characters.

Then `HasRationalCompactIntegrals` holds for every admissible irreducible complex representation of $L$ in the same carrier universe. In particular there is a system of measures supplying rational compact restrictions for all the indicated pairs. The parameter opens may depend on the pair. The Lean hypotheses allow $G$ and the realization to vary with the pair, with $G$ and $H$ in one universe.

The theorem is conditional on these realizations and the initial rationality. For a matrix realization via a rational point group, the group isomorphism, identification of the parabolic data and comparison of norm kernels require their own proofs. No conclusion about a disconnected extension follows from knowing rationality only on the identity component.

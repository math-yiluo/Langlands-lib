# Fixed classes in a Levi product

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv 2410.13504v3, §D.2, p. 181, sums over the
inducing classes fixed by the Weyl element. Lemma 6.3.1, pp. 106–107,
uses a single general linear block and a residual group. The internal
statement `Langlands.Endoscopy.Tempered.LeviFixedClassesStatement`
addresses the indexing for any finite number of factors after grouping
the general linear blocks in cycles.

Let the Levi chart \(\alpha\) be a topological group isomorphism to
\(\prod_i H_i\), taking \(W\) to the product of the \(\theta_i\).
At a distinguished position \(r\), let \(\beta\) identify \(H_r\)
with the residual group, taking \(\theta_r\) to \(\eta\).
Use pairwise inequivalent irreducible admissible residual models
\(R_a\), each equivalent to its pullback by \(\eta\).
For each \(a\), take irreducible admissible factors \(\rho_{ai}\)
with \(\rho_{ar}\simeq R_a\circ\beta\). At each other position
assume \(\rho_{ai}\simeq \rho_{ai}\circ\theta_i\).

There is an irreducible admissible family realizing the pullbacks
of the external products along \(\alpha\). For any family \(L\)
with these models up to equivalence, the different indices give
inequivalent representations and the projection
\(\mathrm{FixedClass}(L,W)\to I\) has a two-sided inverse.
Indeed, equivalence of two products forces equivalent irreducible
factors at \(r\). Tensoring the factor equivalences gives the
forward intertwiner. Evaluating its relation at \(W^{-1}h\) gives
the inverse-pullback convention used by `FixedClass`.

The assumptions concern individual factors. They neither choose
normalizations of their intertwiners nor assert a transfer identity.
The indexing is by isomorphism classes. Weights from repeated
occurrences in restrictions are separate.

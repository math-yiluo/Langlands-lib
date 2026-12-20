# Tangent insertion on the induced terms

Fix `J : Q.CompactJet` and denote its covariant map by $f$. On the compact exterior generators, `insertGenerator` at $a\in U(\mathfrak g)$ prepends $f(a)$ to the wedge and leaves the type vector unchanged. The Leibniz rule for `exteriorPowerDerivation` and covariance of $f$ show that the commutator with a compact Levi element $Z$ is insertion at $\iota(Z)a$.

Let $P_n$ be the compact relative term. The commutator identity gives a compact Levi Lie algebra map from the generators to $\operatorname{Hom}(U(\mathfrak g),P_{n+1})$, with left multiplication on the source of the Hom. It extends to a Lie algebra map from $P_n$ by `LeviInduced.extend_lie`, which is proved by descending the enveloping action through the balancing relations. Evaluating the resulting map defines $J_n(a)$, called `insertion`. Its equivariance reads
$$
 J_n(a)(Xw) = X J_n(a)w - J_n(\iota(X)a)w.
$$
On a symbol, $J_n(1)$ vanishes. Applied to $X$ acting on a symbol, it prepends the compact projection of $X$ because $f(\iota(X))$ is the negative of its tangent class. These are the two evaluations at the identity used in the word length argument.

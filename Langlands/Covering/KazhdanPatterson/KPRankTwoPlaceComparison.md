# Single-place truncated comparison in rank two

`KPRankTwoPlaceComparisonStatement` gives sufficient analytic hypotheses for comparing the genuine and ordinary discrete word traces. This is an internal reduction. The module proves the implication to `KPRankTwoOperatorComparisonStatement` under `KPRankTwoFixedLevelTraceClassStatement`. It does not prove the hypotheses.

## Truncated identity

Fix a number field with compact additive adelic quotient, an even positive covering degree with a primitive root, rank-two trace cover data of parameter zero, the continuous completion identifications over the field, and a nonzero finite right-invariant measure on the covering quotient. There must be a finite set such that each finite enlargement \(V\) has tame complement and the following property.

For arbitrary local splitting data and covering Haar measures at \(V\), choose ordinary local Haar measures there and Haar measures on the ordinary archimedean group and pure archimedean covering subgroup. Choose an infinite place with real or complex chart \(W\), and a Borel probability measure \(\rho\) on its local unitary group. Set \(F=\) `KPArchRadial.placeMass` using this chart, the ordinary archimedean Haar measure and \(\rho\).

A `KPSplitPair` consists of three nonnegative smooth compact bumps \(\alpha,\beta,\gamma\) nonzero at the identity, and a complex coefficient \(a\). For \((p,q) =\) `KPArchRadial.factors W`, use
\[
 \phi(g)=\alpha(p(g))\gamma(q(g)),\qquad
 \chi(g)=\beta(p(g))\gamma(q(g)).
\]
Only these products with the same complementary bump enter the comparison.
For **every** such choice satisfying \(F(\phi)+aF(\chi)=0\), there must be an integrable covering kernel with genuine level trace class. Its integrated action is common to all finite tests. The ordinary action uses the two corresponding correlations with relative weight \(a\).

For each pair of finite tests satisfying the anti-genuineness and regular orbital matching conditions, take sequences of measurable cutoffs on both quotients with omitted measures tending to zero. Write \(G_i(w),O_i(w)\) for `genuineCutoffTrace` and `ordinaryCutoffTrace` on these sets. There must be real heights \(r_i\to+\infty\) and two corrections \(H_i,J_i\) satisfying `LineAsymptotic` at these heights, such that for each word \(w\) there is a complex slope \(d_w\) with
\[
 G_i(w)+H_i(w)-O_i(w)-J_i(w)-r_i d_w\longrightarrow 0.
\]
Thus a linear divergence is allowed, and the constant terms of the two corrections must each have a `LineTrace` representation. The same cutoffs, heights and families work for all words for the given matching pair. The condition makes no assertion about separate geometric terms or a specific choice of truncation.

## Proof of the implication

Enlarge the exceptional set using `kpLinearSphericalProjection_eventually_ne_zero`. By `KPArchRadial.placeMass_unbounded`, the mass divided by the squared $L^1$ norm is unbounded on products with any fixed complementary bump. Apply `exists_kpSplitSignedOrdinaryTrace` with that bound and ordinary fixed-level trace class to obtain a detecting pair satisfying the scalar condition. The scalar condition then gives the genuine kernel. Distinct finite embeddings commute, and the archimedean kernel commutes with the finite actions, so the genuine level hypothesis supplies the required genuine trace and cutoff convergence. The full ordinary discrete compression of the signed test is trace class by linearity and the corresponding result for each correlation. `discrete_word_traceClass` extends this to each word, giving ordinary cutoff convergence. Finally `compare_of_cutoff` compares the constant terms and removes the possible linear divergence.

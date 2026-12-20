# Stable compactly supported trace on a geometric torsor

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–5, compares traces over the transverse locus using the simply transitive actions and the equality of orders of isogenous abelian varieties. This module proves the trace calculation for a finite type commutative group scheme $G$ acting on a separated scheme $X$ of finite type over a finite field $k$. It leaves the construction of such scheme models for the Hitchin fibres open.

For a prime $\ell$ different from the characteristic, `stableFrobenius` is the restriction of geometric Frobenius to the common invariant spaces for geometric translations on compactly supported cohomology. `isCharacterFrobenius_stable` records the restriction property. `stableTrace` is the alternating sum of the traces on these spaces with coefficients in $\overline{\mathbb Q}_\ell$.

The proof applies `schemeTrace` to the trivial component character. Pushing the formula through any field identification with $\mathbb C$ maps every summand of the weighted cardinality to the reciprocal of its automorphism order. This gives `stableTrace_eq`, with right hand side $\#G^0(k)$ times the unweighted twist groupoid cardinality.

If the geometric action is simply transitive and the space of geometric points nonempty, `stableCard_of_torsor` makes this cardinality one. Pulling the resulting formula back by injectivity proves `stableTrace_of_torsor` in the original coefficient field. Applying `neutralOrder_eq_of_isogeny` to a finite surjective map between neutral groups proves `stableTrace_eq_of_torsors`.

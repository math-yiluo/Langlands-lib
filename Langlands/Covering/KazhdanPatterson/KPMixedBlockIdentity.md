# Passing from two limiting trace formulas to the discrete block identity

For a scale $a$, a linear word function $L$ and a covering word function $T$, `KPMixedBlockIdentity` requires

$$
 T+G+Q=a(L+H+P).
$$

The corrections $G,H$ have `KPBlockWordExpansion` with respect to `KPGenuineBlockSystem`, and $P,Q$ have `KPDiffuseWordExpansion` at a common good finite place. This is an internal extension of the comparison in `KPUniformLeviComparison`, incorporating separate continuous terms and allowing geometric sums to have limits as the set of places grows.

`of_leviLimits` uses a system of geometric coefficients with `OrbitalIdentities` on every Levi. For each word, take a finite list of compatible matching Levi series and arbitrary weights that may vary with the set of places. The two limit hypotheses identify the weighted linear sum with $L+H+P$ in the limit and the weighted covering sum scaled by $an$ with $T+G+Q$ in the limit. Here $n$ is the degree of the cover. For this word, `LeviCoefficientSystem.compare_series` applies simultaneously to the finitely many series for all sufficiently large sets of places. Its factor $n$ gives eventual equality of the two nets after multiplying the linear side by $a$. Uniqueness of the limit gives the identity. Finite sums of intertwined covering traces and of linear block terms supply $G$ and $H$ respectively.

`discrete` assumes the principal traces $L,T$ are atomic word functions. It rewrites the comparison as

$$
 (aL-T)-(G-aH)=Q-aP.
$$

The right side is diffuse by taking a disjoint union of the integration spaces and scaling the densities. The left side is atomic. One-place separation yields the discrete identity $aL-T=G-aH$, giving `KPGenuineBlockIdentity`. This argument does not establish the spectral limits, the orbital identities, or the hypotheses on the individual terms.

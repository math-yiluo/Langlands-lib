# Support columns after a change of base

This module derives the stalk comparisons used for the perverse cap
coefficients of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§7.4.7 and Proposition 7.7.4. It assumes a map $g:Y\to X$, a comparison
of geometric fibres over $x$ and $y$, and isomorphisms
$K_i[n-i]\simeq g^*(B_i[-i])$ for objects of the two hearts. No assertion
that pullback in general preserves perversity is required.

`supportColumnIn` and `supportColumnOut` compose the shifted support
retract, the chosen perverse inclusion or projection, and the ambient
retract. The ordinary stalk shift used by `capColumnShift` agrees with
`stalkShiftIso` followed by transport of degree. Naturality on the support
retract then gives `capCellIn_eq` and `capCellOut_eq`, expressing both
cell maps using these composites.

`pullColumnIn` and `pullColumnOut` use the given isomorphisms to write
those maps on $Y$. For row $j$, `pullColumnIso` compares the ordinary
stalk of $K_i$ in degree $-j+n$ with that of $B_i$ in degree $-j$.
It first undoes the local shift to work in total degree $i-j$, uses
the column isomorphism and the inverse comparison of stalks, then
applies the shift on $X$. The two `pullColumnIn_apply` and
`pullColumnOut_apply` identities follow by naturality of `compareStalk`
and cancellation of the intervening isomorphisms. They apply to any
point with the specified fibre comparison.

# Constant normalizer representatives on the regular toral locus

`Langlands.Ngo.ToralStabilizer.constant_centralizes` gives the Weyl group
step in the split centralizer calculation of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §1.4, pp. 12–13. This is a derived lemma using
`ToralWeylFreeStatement` as a hypothesis.

Let $i:T\to G$ be the split maximal torus of a pinning over $k$ and assume
`GoodCharacteristic` for its base. Take a nonzero commutative $k$-algebra
$A$, a toral tangent $\xi$ over $A$ with coordinates $x$, and assume that
the product of all root forms evaluates to a unit. If a point $n$ of the
normalizer over $k$ fixes $di(\xi)$ after extension to $A$, the lemma
shows that $n$ centralizes $T$ over $k$. This applies even when $A$ has
nilpotents. The nonzero condition is needed to detect a constant Weyl
element by evaluation.

Write $\sigma$ for the automorphism induced on $T$ by conjugation by
$n$. Since the inverse adjoint action also fixes $di(\xi)$, the formula
`IsNormalizingPoint.conj_comp` applied to $n^{-1}$ and the dual-number
point $\xi$ gives $i(\sigma^{-1}(\xi))=i(\xi)$. The closed immersion $i$
is monic, so $\sigma^{-1}(\xi)=\xi$. The image comparison in
`Langlands.GroupScheme.weylGroup` realizes the action on characters as
a Weyl element $w$ with $w\chi=\chi\circ\sigma^{-1}$. Taking the
coefficients of $\epsilon$ in character values gives equality of the
coordinates of $w\chi$ and $\chi$. These linear functions generate the
toral algebra, so $x$ kills every $w(f)-f$ and hence the ideal they span.

The split coordinates give finite free integral character and cocharacter
lattices. If $w$ were nonidentity, `ToralWeylFreeStatement` would put a
root form in that ideal. Its value would then vanish, contradicting that
it divides a unit in $A$. Thus $w=1$, and the kernel comparison in
`Langlands.GroupScheme.weylGroup` gives the asserted centralizer membership.

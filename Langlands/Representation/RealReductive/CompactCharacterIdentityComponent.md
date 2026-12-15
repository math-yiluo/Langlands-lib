# The full compact sum from the identity component

Let $H=G^\circ$ and let $\mathfrak t$ be a compact Cartan. The equivalence
`connectedCartanForm` pulls linear forms on $\mathfrak t$ back to the same
Cartan viewed in the Lie algebra of $H$. The root comparison in
`EllipticCartanIdentityComponentRoots` carries the positivity test at a
regular element to its counterpart in this Cartan.

`compactCharacterWeylSum_connected` identifies the normalized Weyl sum in
$H$ for the pulled-back parameter and positive roots with the sum in $G$
indexed by the connected Weyl group. On each summand, precomposition
preserves evaluation and commutes with the half-sum by
`rho_image_comp_of_surjective`. The two inverse Weyl actions agree by
lifting a class to its normalizer representative and comparing adjoint
actions. Reindex by `identityComponentCompactWeylEquiv` and use the equality
of the dimensions of the symmetric and split central spaces.

Suppose $U$ is normal of finite index and contains $H$. Assume that every
element of $U$ acts on the Cartan as an element of $H$ does, and that all
pointwise stabilizers belong to $U$. Let $\theta$ on $H$ satisfy the compact
Cartan formula there for the pulled-back data. For regular $g=\exp X$ with
$X\in\mathfrak t$, `fullCompactCharacterSum_eq_connected` gives

$$\mathrm{fullCompactCharacterSum}(X)=\sqrt{|D(g)|}
  \sum_{q\in G/U}\theta(r_q^{-1} g r_q),$$

where $r$ is `compactNormalizerRep`. The identity component has full
norm-one subgroup because it is connected with a compact Cartan. Thus
`normalized_eq_compactCharacterWeylSum` applies in $H$. Its discriminant
agrees with the ambient one by `weylDiscriminant_identityComponent`.
Apply this evaluation to each inverse conjugate in the decomposition of
`fullCompactCharacterSum_eq_sum`, using invariance of the discriminant.

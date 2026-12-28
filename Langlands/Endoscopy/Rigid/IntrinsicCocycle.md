# Changing the stable conjugacy in the rigid invariant

The lemmas here give the cocycle calculation behind the independence assertion of Kaletha, *Rigid inner forms of real and p-adic groups* (2016), Proposition 5.6. They use the definition of `invariantCocycle` in `InnerTwist`.

Suppose the conjugators $g_1,g_2$ send $\delta_1,\delta_2$ to the same point after the twist isomorphism. By injectivity of this isomorphism, $g_0=g_1^{-1}g_2$ carries $\delta_2$ to $\delta_1$. Its Galois orbit map is locally constant by inversion and multiplication. This gives the stable conjugacy `between` for the trivial twist.

Write $\kappa_i$ for the equivariant identification of the torus points with the centralizer of $\delta_i$. The inverse of $\kappa_i$ respects the distinguished subgroups because the square identifying the finite central subgroup commutes and the map between the finite groups is an isomorphism. Thus `liftInvariant` pulls the invariant cocycle itself back to the torus. A cohomology relation between two images under $\kappa_i$ lifts by taking the inverse image of the element witnessing that relation. By [`RigidH1.map_injective`](DeltaIIIOneReduction.md), the lifted cocycle represents the class specified in the factor.

Let $z(w)$ be the twist cocycle and write $w(g)$ for the action via the Galois projection. The torus comparison $\varphi$ acts by conjugation by $g_0^{-1}$. In the ambient group the calculation is

$$
g_0^{-1}\bigl(g_1^{-1}z(w)w(g_1)\bigr)g_0
\cdot g_0^{-1}w(g_0)
=g_2^{-1}z(w)w(g_2).
$$

The second factor is the invariant cocycle for the trivial twist. The second torus inclusion is injective on points, so `product` obtains the equality on torus cocycles and passes to classes. Applying it to the three lifts gives `changeClass`, namely $c_2=\varphi_*c_1\cdot c_0$ with $c_0$ mapping to the intervening invariant.

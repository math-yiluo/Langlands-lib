# The nonstandard weighted fundamental lemma for Lie algebras

`PairedLocalIdentity` states Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, arXiv:2611.26750v1, Theorem 17.9 (p. 174).
It uses Definition 2.1 (p. 18), the stable recursion of Definition 16.5
(p. 152), and the paired data, measures and index convention of
Definitions 17.1–17.6, Remark 17.7 and Notation 17.8 (pp. 172–173).

## The comparison of parameters

The local field $F$ has prime characteristic $p$. An isogeny of based
root data $\psi$, a common action $\rho$ through a finite unramified
quotient $\Gamma$, and a compatible Levi pair $M$ specify the two
systems of roots, actions and lattices. The hypothesis `ρ.GoodAt p`
requires the character lattices to agree over $\mathbb Z_p$ under
$\psi^*$, and both geometric Weyl groups and both torus monodromy
images to have orders prime to $p$.

The parameters $b,c$ are integral Levi Weyl orbits of toral points,
rational over $F$ and regular for the respective ambient groups over
the separable closure. Regularity of their reductions is not required.
For representatives $X,Y$, `PairedPoint ψ X Y` asks that
$Y(x)=X(y)$ whenever $x,y$ are integral characters and $\psi^*x=y$
in the rational character space. This realizes the toral map of
Proposition 17.5. `PairedPoint.existsUnique` uses `padicComparison`
and `characterComparison` to construct the point by extension of
scalars. Clearing denominators by a common integer prime to $p$ gives
uniqueness by cancellation. This argument also applies to tori in
characteristic two. `PairedPoint.transport` verifies agreement with
`toralTransport` whenever its unit hypotheses hold.

## The stable values and measures

`StableLieFamily` assigns local Lie families to the reachable root
systems for the trivial induction of the Levi. The lift of the
identity has every root by `trivial_node`, so its fixed centre is
the ambient fixed centre. `RootInduction.full` selects its row.
At every row the parameter is obtained by restriction of the same
toral representative. `stable` evaluates `LieSumData.stableValue`
at the full row. The input at each node is the discriminant-weighted
rational class sum for the model Lie lattice with character one,
and the recursion subtracts the proper terms with their inverse
fixed centre indices.

`Unramified` requires quasi-split groups and integral pinned families
throughout. The first frame is Weyl and Galois invariant. The second
is its transport by `realPush ψ`, and both families use the induced
frames in all rows. The ambient groups retain hyperspecial mass one.

`PairedAt` requires corresponding representatives and two centralizer
charts at the full rows. The chart characters composed with the inverse
of the integral restriction give coordinates on both centralizer tori.
In these coordinates `PairedHaar` requires a morphism realizing a
prime-to-$p$ multiple of the rational pullback, inducing an isomorphism
on compact open subgroups of equal mass. On each side `Uses` requires
that one torus measure give all the stabilizer measures through
topological group isomorphisms, at every node and every rational class.
The two maximal compact subgroups need not both have mass one.
`stable_scale` applies `LieSumData.value_scale` to each class sum and
`StableTower.stable_scale` to the recursion. Multiplying all centralizer
measures by $a>0$ multiplies the stable value by $a^{-1}$.

## The coefficient and the identity

Write $Q_H^\vee$ for the integral span of the coroots of $H$. The
asserted equality is

$$
S_{M_1}^{G_1}(b)=
\frac{[(Q_{G_2}^\vee)^\Gamma:\psi_*((Q_{G_1}^\vee)^\Gamma)]}
     {[(Q_{M_2}^\vee)^\Gamma:\psi_*((Q_{M_1}^\vee)^\Gamma)]}
S_{M_2}^{G_2}(c).
$$

`CommonAction.coefficient` uses the relative index of two lattices,
the index of their intersection in the first divided by its index
in the second. The fixed subgroups are taken after integral span.

`stable_zero` proves vanishing outside the integral locus assuming
`ToralIntegralStatement`. With an integrality-preserving equivalence
of regular parameters and `PairedAt` on the integral locus,
`PairedLocalIdentity.regular` uses this vanishing to deduce
`PairedRegularIdentity` from the displayed identity. This module
does not prove the displayed identity or construct the local group
models and compatible measures.

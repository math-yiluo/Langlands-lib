# Functoriality of the minimal congruent quotients

Let \(K\) be the maximal unramified extension of a nonarchimedean local field
\(F\), and let \(O\) be the integers of \(K\). The quotient maps in `MoyPrasad`
come from the action of a torus homomorphism on the minimal congruent point
filtration and from the action of its differential on the minimal congruent
Lie filtration. The functoriality of the point filtration is Kaletha–Prasad,
*Bruhat–Tits Theory. A New Approach* (2023), Proposition B.10.10. The induced
case of Proposition B.6.9 uses the resulting transport on quotients, with
Corollary B.10.13 identifying the minimal congruent and standard filtrations.

`minimalCongruentQuotientMap_id` and `minimalCongruentQuotientMap_comp` check
identity and composition on a representative of each point class. On the
ambient rational points these laws are postcomposition by the identity and
postcomposition by two successive homomorphisms. The Lie counterparts
`minimalCongruentLieQuotientMap_id` and `minimalCongruentLieQuotientMap_comp`
check a representative of each Lie class using `GenericLie.map_id` and
`GenericLie.map_comp`.

For an isomorphism \(e : T \simeq U\), the inverse morphism induces the inverse
quotient map by the two composition laws. This gives
`minimalCongruentQuotientEquiv` on the point quotients and the \(O\)-linear
`minimalCongruentLieQuotientEquiv` on the Lie quotients. Their forward maps
are `minimalCongruentQuotientMap` and `minimalCongruentLieQuotientMap` applied
to the forward morphism of \(e\). Both constructions apply at any pair of
nonnegative depths. In each quotient the denominator is the intersection of
the two relevant subgroups or submodules, viewed inside the numerator.

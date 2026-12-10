# The Cartan involution on an adjoint exterior power

The differential \(X\mapsto -X^\dagger\) of the Cartan involution preserves the Lie bracket because the dagger reverses the order of multiplication. `complexLieCartan` extends this involutive automorphism complex linearly. On the adjoint representation it intertwines the action of \(g\) with the action of \(\theta(g)\) by the identity \(\theta(gXg^{-1})=\theta(g)\theta(X)\theta(g)^{-1}\).

`exteriorCartan` applies the induced map on the exterior power. Functoriality proves that it is involutive and intertwines the twisted group action. The derivation on the exterior power is natural under linear maps that intertwine the derivatives. This gives the corresponding intertwining identity for the complex Lie algebra.

The Cartan involution is the one in Wallach, *Real Reductive Groups I* (1988), §2.1.1 and §2.1.4. The exterior power identities follow from the adjoint actions and serve the compact and noncompact decomposition used by Knapp, *Representation Theory of Semisimple Groups* (1986), p. 464.

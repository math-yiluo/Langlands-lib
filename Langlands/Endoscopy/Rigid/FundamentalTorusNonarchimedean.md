# An elliptic torus accounts for all local classes

Let \(F\) be a nonarchimedean local field, \(K\) a separable closure and
\(G\) a connected reductive \(F\)-group. The two results in
`Langlands.Endoscopy.LocalDuality` give a maximal torus \(T\) for which
\(H^1(F,T)\to H^1(F,G)\) is surjective. Both results apply to \(G\)
without any quasi-split hypothesis.

## Choosing the torus

`exists_ellipticChoice_of_reductive` starts with a maximal torus and its
associated data on the simply connected cover of the derived group. It
uses `scTorusRootDatum` and `ellipticWeylTwist` to twist the Galois action
on the latter torus's cocharacter lattice by a Weyl cocycle so that the
twisted action has no nonzero fixed vector. `normalizerCocycleLift` lifts
this cocycle to the normalizer on the cover.

`normalizerCocycleRealizationReduction`, applied with
`preimageTorusCentralizer`, produces another maximal torus and a lattice
equivalence intertwining the actions. Applying the intertwining identity
at \(\sigma^{-1}\) shows that a fixed vector for the new torus pulls back
to a fixed vector for the twisted action. It must vanish. This proves
`IsEllipticChoice` for the new choice.

## Lifting a class

`surjective_schemeH1Map_of_elliptic` fixes **any** such choice before
taking a continuous cohomology class \(x\) of \(G\). The local invariant
`reductiveInvariant` assigns to \(x\) an element \(b\) of the torsion
subgroup of the Galois coinvariants of \(\pi_1(G)\). By
`ellipticProjection` this element lifts to the corresponding group for
\(T\). The bijection `torusToReductive` from `torusFundamental` and the
class isomorphism from `torusDuality` then give a class \(y\) of \(T\).
Compatibility with torus duality identifies the invariant of \(y\) with
the chosen lift. Functoriality sends it to \(b\), and injectivity of the
invariant on \(H^1(F,G)\) identifies the image of \(y\) with \(x\).

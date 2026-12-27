# Choosing a based derived cover on the preimage torus

The comparison in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.3, pp. 150–151, uses simply connected covers
of derived groups with compatible bases. `DiagramDerivedCover.Based`
records a pinned source, its derived covering map to the given pinned
group and the equivalence of simplicity under the root index map.
`nonempty_based` proves existence over a field for a connected
reductive group with a pinning over its separable closure.

First, `choose_base` works over a splitting field. Given the ambient
pinning and a pinning of the covering group, suppose the latter's
torus maps to the former's torus in a commutative square. This gives
a morphism from the covering torus to the scheme-theoretic preimage
of the ambient torus by the pullback property. Maximality makes this
an isomorphism. `SplitPinning.nonempty_derivedCoverPinning` also
provides a compatible split pinning on that preimage. Comparing the
two tori using the identity of the covering group gives an equivalence
of the two root data. The proof transports the compatible base along
this equivalence and obtains the root and coroot formulas by composing
the two torus maps.

For `nonempty_based` the torus of the original pinning is maximal
over the ground field by descent of closedness and maximality.
`simplyConnectedDerivedCoverExistence` supplies a derived subgroup
and its simply connected cover. With this choice of group and torus,
`AlgebraicFundamentalGroup.Choice.scInclusion_isMaximalTorus` gives the
maximal preimage torus over the ground field. It splits over the
separable closure, so it admits an initial pinning there. Base change
of the pullback square gives the hypothesis of `choose_base`.
Changing the base and choosing new root vectors keeps the same torus
and inclusion. `DiagramDerivedCover.ofTorus` then gives the pinned
map with its Galois compatibility. No bound on the residue
characteristic is used.

# Finiteness and separation of matching pairs in torus coordinates

`PairFiniteness.finiteness` proves `PairFiniteness.Statement` for the
family, coordinates and geometric compatibility specified there. This
is the argument of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.5–X.7.6, pp. 1234–1237, with the
finiteness step using the elliptic norm bound.

Take two pairs with the same parameter. Their aligned representatives
are equivalent in two-term cohomology, so `aligned_equivalence`
provides an equivalence of the two matrix data compatible with the
dual torus embeddings. Since `EllipticCharts.separated` excludes
repetitions, the two indices agree. The equivalence is now an
automorphism of that datum. `Marking.transport` carries the first
chosen representative to the geometric class of the second.
`OuterCharts.orbitOf_eq_iff` gives equality in the orbit quotient.
Both representatives belong to the indicated orbits by
`Marking.represents`, proving injectivity on the disjoint union.

Under the finite order and ellipticity hypotheses, with every parameter
in `SplittingFiniteness.bounded` for a common character and finite set
of finite places, this injection embeds the fibre in that bounded set,
which is finite by `EllipticFiniteness.finiteness`.
For the localization assertions, `WeilLocalization.localization` gives
injectivity of the pair of cohomological invariants at a place with a
single prolongation. Compose with the injection just proved. Finally,
for distinct pairs with equal localized classes apply the separation
clause of `SplittingFiniteness.finiteness` for each prescribed finite
set. That clause applies to all parameters and is independent of the
central character used in the bounded set, so the proof takes the
trivial character for this application.

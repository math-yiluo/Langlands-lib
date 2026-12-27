# Rational chambers and quasi-splitness on the barred covers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 148, uses quasi-split barred groups $\bar G$ and $\bar H$. The
Levi and Lie constructions use their simply connected derived covers.
`BarredCharts.ofQuasiSplit` supplies the two corresponding fields of
[the charts](PinnedBarredDescent.md) from the rational chamber of the
[barred pinning](DiagramBarredPinning.md) and quasi-splitness of
$\bar H$. It still takes the Lie and root data, the parabolic lift,
the original Borel, the reference coordinate compatibilities and the
regularity test.

For a [cover in the pinned coordinates](DiagramLieCover.md),
`DiagramPinned.galois_cover` first compares the ordinary Galois actions
on cocharacters. The torus identity for the cover is an equality of
composites from the multiplicative group. Transport it by naturality
and cancel the inclusion of the lower torus. The contravariant
coweight action uses the inverse Galois element here.
`chamber_cover` compares with the cover identity for the pinned actions
by applying their inverses. If the lower chamber is rational, the two
actions upstairs agree after composing with the map of lattices. An
injective map then detects equality. `DiagramParabolicLift.upper_chamber`
gets injectivity from the embedding into the original cocharacter
lattice and the identity `DiagramAmbient.lift`.

For `DiagramPinned.quasiSplit_cover`, take the adjoint quotient of the
lower group. It is quasi-split, and its derived group is the whole
quotient by semisimple perfectness. The central surjection to the
quotient induces a central isogeny on derived groups. Lift
quasi-splitness first through this isogeny and then through the simply
connected cover of the derived group. This argument requires no
rationality condition on the chosen chamber of $\bar H$.

# Local coordinates for the invariant weighted integral

These are coordinates for Mœglin–Waldspurger, vol. 1, I.1 and II.1.1,
II.1.6–II.1.10. The base field is non-archimedean of characteristic zero.
The chosen rational point identifies the twisted space with its group carrying
the right twist of `SourceSpace`. All ordinary orbital integrals use the
normalization and measures of that space.

`LocalTriplet X` relates this chart to `MW.NonarchTriplet`. Its character
agrees with evaluation of the pinned Weil class under a family realizing
the natural extension of a torus character law. The law and the family
are inputs from local duality. The dimension for induction is computed
on the Lie algebra of a represented derived subgroup. This uses the
characteristic zero convention that the simply connected central cover
has the same dimension. `Inner` tests quasi-splitness, geometric innerness
and triviality of the class.

`LocalSystemB` puts `IsSystemB` on the geometric images of all rational
semisimple points. Its subgroups are the neutral centralizers of the supplied
semisimple models, and its Galois action is specified by composition on
geometric points. The root coordinates, torus characters and quasi-split
actions in `CentralizerRootData` are supplied as data. Constructing the
absolute root systems in these coordinates is separate from checking the
two compatibility conditions on the functions.

For a fixed `SourceLevi X M`, an `Intermediate` has maps both on groups
and on spaces. The latter remember the origins. The finite list in
`InvariantInputs` covers every such proper intermediate space once up to
equality of its image on rational points. The group at the upper end is
proper in \(G\), while the lower inclusion can be an equality.

The trace formula inputs are a weighted distribution \(J\) on compact
representatives, the maps \(\phi_L\) to the almost compact orbital
quotients, and lower invariant rows with finite height dependence. These
are supplied in the chosen measure coordinates for the same weight system.
The descent of the difference through the compact orbital kernel is an
explicit hypothesis. `InvariantInputs.row` applies `equivariantWeighted`
to these data on `sourceGeom M`. `InvariantInputs.integral` extends it
linearly to the full dual to allow composition with the endoscopic sums.
No formula for that extension away from the geometric subspace is required.
The analytic construction of \(J\) and \(\phi_L\) and the identification
of the lower rows by induction are separate inputs to this calculation.

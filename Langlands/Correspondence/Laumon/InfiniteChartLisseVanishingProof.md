# Vanishing of the Fourier kernel cycles over the lisse locus

`Langlands.Henniart.Laumon.infiniteFourierLisseVanishing` proves
`InfiniteFourierLisseVanishingStatement`. For every prime `ℓ ≠ char k`,
nontrivial `ℚ̄_ℓ` character and bounded constructible input `K`, the vanishing
cycles of the extended Fourier kernel on the chart at `∞'` restrict to zero
over every open of the source affine line on which all cohomology sheaves of
`K` are lisse.

`infiniteFourierUnitVanishing` first applies
`infiniteFourierUnitVanishing_of_torsion` to the constant input. The inputs are
universal torsion local acyclicity, its transport by retracts and source open
immersions, the finite-coefficient nearby-cycles vanishing theorem and the
integral model of the kernel on `A × D'`. The torsion reduction has zero stalks
on the special fibre. Local acyclicity kills its nearby cycles there, and
derived completeness and coefficient change give vanishing after
rationalization. The special restriction is zero by extension by zero, so the
vanishing cycles of the constant kernel are zero on `A × s̄_∞'`.

The theorem `infiniteFourierLisseVanishingReduction` then gives the full lisse
result. Over the lisse locus the extended kernel factors as the constant
kernel tensored with a pulled-back dualizable complex. The specialization map
commutes with twisting by this complex, so its cone vanishes there.

The sources are Katz–Laumon 1985, Théorème (2.4.4), p. 376 of Publ. Math. IHÉS 62,
and Laumon 1987, Théorème (1.3.1.2) and Remarque (1.3.1.3), printed p. 146, and
Proposition (2.3.3.1)(i), printed p. 161.

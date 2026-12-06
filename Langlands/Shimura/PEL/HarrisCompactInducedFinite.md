# The finite vectors of Harris compact-picture realizations

Two continuous equivariant injections of dense range from the same
exponential compact picture into finite Hilbert sums identify the
compact-finite parts of the sums. The parameters may differ. The action
of the norm-one compact subgroup on the section space is right translation
at every parameter, since the inducing factor for translation within that
subgroup can be chosen to be the identity. For a finite-dimensional inducing
space, `compactFiniteEquiv_harrisCompactRealization` applies
`compactCoinducedFiniteEquiv` to the common section action.

The norm-one compact subgroup identifies with the multiplier-one factor of
the Harris centralizer \(K_\infty\). For a constituent with central character,
the orbit spans for that compact factor and the full centralizer agree.
Coordinate projections and the finite product lemma for finite vectors
identify the finite vectors of a Hilbert sum with the product of those of
its constituents.

At an element of \(K_\infty\), each constituent acts by the corresponding
normalized compact element followed by the scalar of the positive central
factor. When both sums have the same central character, the compact
intertwiner commutes with this scalar and hence with the entire centralizer.
This proves `HarrisCompactFamilyEquivalent.ofCompactRealizations` using
compact coinduction and the decomposition of Harris centralizer elements
in `HarrisGKDeterminationGeometry`.

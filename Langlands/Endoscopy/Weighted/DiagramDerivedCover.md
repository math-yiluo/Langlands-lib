# Integral and rational lattices of the pinned derived covers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
pp. 150–151, compares tori using simply connected covers and the
connected center. The following construction isolates the lattice
properties of an individual cover used in this comparison.

For pinned groups `a` and `m` over a field with chosen splitting
extension, `DiagramDerivedCover a m` records a morphism from `a` to
`m`, its integral map `e` on cocharacters, a bijection of root indices
and `IsDiagramLieCover` for those maps. This includes a factorization
through the simply connected cover of the derived group of `m`, the
torus square, the root and coroot identities and compatibility with
the pinned Galois actions.

* `full` extends simple connectedness to the splitting field and
  applies `splitSimplyConnectedCorootSpan` to the pinning there. The
  coroots generate the cocharacter lattice of `a` integrally.
* `of_corootSpan` works for any based datum with this generation
  property. The Weyl norm of a character is fixed and hence annihilates
  each coroot. Perfect duality makes the norm zero. Summing the
  differences between the character and its Weyl translates puts the
  Weyl group order times the character in the integral root span.
  Tensoring with the rationals and dividing by the order gives the
  spanning assertion for roots. For coroots the same argument with
  multiplier one suffices. `semisimple` applies this to `a`.
* `image` identifies the range of `e` with the integral coroot lattice
  of `m` by the coroot identities, the bijection of indices and `full`.
  For `injective`, the rational map on the direct sum of the covering
  lattice space and the center of `m` is bijective by
  `DiagramLieCoverLattice.psi_bijective`. Restricting to pairs with
  zero central coordinate gives injectivity on the original lattice
  since it embeds in its rationalization.

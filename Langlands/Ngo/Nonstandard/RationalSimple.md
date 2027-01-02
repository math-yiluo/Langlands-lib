# Interpolation with simple discriminant away from rational marks

Let $X$ be a smooth proper geometrically connected curve over a finite field
$k$, with the pinned and twisted characteristic data `H : CameralChartData X`.
Fix the number $n$ of rational marks and the truncation length $N$. The two
thresholds below are uniform in the twisting line bundle $D$, the choice of
formal discs with distinct rational centres, and the local sections of the
twisted characteristic base on the length $N$ neighbourhoods.

* `rationalInterpolationThreshold` gives a degree bound above which every
  such prescription lifts to a global section over $k$.
* For $N\ge 2$, `rationalSimpleThreshold` gives a degree bound above which
  every prescription lifts to a section with simple discriminant away from
  the marks over every sufficiently large finite extension $L/k$. The bound
  on $[L:k]$ may depend on $D$, the discs and the prescription.

These are derived versions of the restriction and transversality steps in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6, used in §8.8.7.
The bounds on the degree are existential. The conclusions concern interpolation
and the discriminant of this characteristic base. They impose no anisotropy
condition and make no trace comparison.

`SimpleOutside` applies `SimpleAt` after every $k$-embedding of $L$ into
$\bar k$ at each geometric point outside the marked support. This means that
on some arc through the point the discriminant has order less than two.
`support_eq` identifies the underlying points of the geometric discs with the
original marked support, since each spectrum of a field is a singleton.
`simpleOutside_iff` then follows from scalar extension of represented sections.

For both proofs choose the affine representation and disc charts by
`rationalSectionChart`. For the first use `jetThreshold` to get surjectivity
and `interpolate` to lift the specified local maps. For the second apply
`fiberThreshold` to the same type of coordinates. Compatibility gives the
generic simple zero test on the fibre over the prescribed vector. Apply
`SimpleGeneric.sections_large` with the whole ambient space as the open,
and take the section represented by the resulting vector over $L$.
`realizes_iff_sectionOver` for one embedding recovers the required equality
of restrictions over $L$, and `simpleOutside_iff` gives the geometric
conclusion simultaneously for all embeddings.

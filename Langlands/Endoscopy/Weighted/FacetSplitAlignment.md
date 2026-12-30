# Aligning the full fixer by the split Lie filtration

`exists_aligned_fixer_of_splitLattices` uses the two hypotheses
`KPLieGaloisTransportStatement` and
`FacetTameSplitFullLatticeStatement` of `FacetTameSplitFullLattice`.
The first intertwines the Lie filtration with the Galois action on the
building over a finite Galois extension. The second supplies the full
Lie filtration comparison for a chart defined over a tame splitting
field, testing every Lie vector over that field.

Fix a valid building assignment satisfying unramified descent and a
normalized chart realizing a transport. Assume the Waldspurger good
prime and rank bounds, take a position of the transport and prescribe
a maximal split torus whose geometric points lie in the chart torus.
The conclusion is `Chart.KPFixerAt` for a translated apartment point
whose translating element identifies the datum's torus with the
prescribed torus up to isomorphism.

Choose a finite tame Galois extension \(l/F\) using `facetTameSplitField`.
The split comparison gives a point \(y\) whose lattices at depth \(ed\)
are the chart bounds at depth \(d\) pulled back through the embedding
\(j:l\to F^{\mathrm{sep}}\). Here \(e\) is the ramification index.
We use `facetTameSplitFixedPoint_of_fullLattice` for both this comparison
and Galois fixation. Its argument is as follows.
Lift an element of \(\mathrm{Gal}(l/F)\) through \(j\). The position
condition makes the geometric bounds invariant under the lift. By the
Galois transport hypothesis the translate of \(y\) therefore has the
same lattices as \(y\) at each rational depth \(q=e(q/e)\).
`kpLatticePoint` gives equality of the points. The range clause of
`tameBuildingDescent` now yields \(y=\iota z\) for a ground-field point
\(z\).

Conjugate the datum's maximal split torus onto the prescribed one by
\(g\in G(F)\). Take a generic cocharacter of the datum's torus and
compose with its inclusion, giving \(\psi\). The chart torus condition
and `Chart.inApartment_restrict` put the conjugate of \(\psi\) in the
chart apartment. By `FacetSplitWeightPart` and the full split comparison
its extended weight projectors preserve all rational-depth lattices
at \(y\). Transporting the grading back by \(g_l\) yields the
\(\psi_l\)-grading at \(\iota(g^{-1}z)\). `FacetSplitLatticeApartment` therefore
places \(g^{-1}z\) in the original apartment, using `kpLatticePoint`
over \(l\) for separation. This is the alignment in `exists_aligned_of_splitBound`.

Finally `Chart.fixes_iff_of_splitLattices` from `FacetSplitFixer` identifies
the full chart fixer with the bounded stabilizer of \(z\).
This argument uses descent of the point and needs no comparison of
the Lie lattices at \(z\) over \(F\).

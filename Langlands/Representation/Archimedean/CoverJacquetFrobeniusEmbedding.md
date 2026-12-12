# Injectivity of the covered Frobenius map

For a minimal parabolic pair on a finite central cover,
`RealReductiveGroup.coverCompactFinite_eq_bot_or_eq_top` proves that a subspace
of the compact-finite smooth module stable under the lifted maximal compact and
the differentiated real Lie algebra action is zero or the whole module. The
Hilbert closure of its image is invariant under the lifted compact by
continuity and under the identity component by
`IsCompactFiniteLieStable.apply_mem_closure_connectedComponent`. The split and
nilpotent factors of the lifted Iwasawa decomposition belong to that component
by their exponential paths. Hilbert irreducibility forces the closure to be
zero or the whole Hilbert space, and compact admissibility recovers the original
subspace by intersecting the closure with the compact-finite vectors.

`CoverJacquetEigenquotient.frobeniusCompactFinite_injective` applies this to
the kernel of the Frobenius map. Compact equivariance gives stability under the
lifted compact. If a compact restriction vanishes, its Iwasawa extension is
zero, so the derivative formula gives stability under each real Lie direction.
At the compact identity the map evaluates to the surjective Jacquet projection
to the nonzero inducing space. The kernel is therefore zero.
`CoverJacquetEigenquotient.frobeniusCompactFiniteEquivRange` identifies the
compact-finite smooth module linearly with its Frobenius image.

This is the irreducibility step in the Jacquet-module construction for the
subrepresentation theorem. [Wallach, *Real Reductive Groups I*, §3.8](https://doi.org/10.1016/C2013-0-10714-2)

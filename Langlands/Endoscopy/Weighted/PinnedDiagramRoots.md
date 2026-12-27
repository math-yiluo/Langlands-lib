# Pinned root data in the compact alternatives

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.1–5.4,
pp. 147–154, first passes to the torsion point of the compact element.
The unramified case uses a compatible integral representative, the
connected centralizers and the root data of the comparison on their
covers. This module connects the root data to the alternatives and the
rational product in `PinnedDiagramCases` and `PinnedDiagramPairs`.

`GeometricTarget.BarredRoots` is indexed by the ambient centralizer
at the unramified diagram. It uses the actual first centralizer pinning
and the comparison of the ambient centralizer pinning with a rational
one. Its inputs include the Lie diagram data with the two covering maps,
an identification of the original torus lattice respecting the twist,
fixed torus and projection, the original Borel, the upper pinned cover
with folding data, quasi-splitness of the barred endoscopic group and
the signed root tests. The tests include ambient regularity at the
original target point.

`BarredRoots.charts` applies `DiagramParabolicCover.lift` and
`BarredCharts.ofQuasiSplit`. This provides the parabolic lift, the upper
chamber and quasi-splitness of the second cover. `BarredRoots.exists_matching`
then uses `PositionedDiagram.exists_matching` with these very charts.
The resulting family has the full and surviving products, fibre
equivalence and multiplicity of `PinnedDiagramPairs`.

`compact_matching` applies `compact_diagram` to a pinned row with
compact target. The hypotheses include root norms, the torsion
coordinate statement and the matching classes statement. Empty rows
give emptiness of all three loci and vanishing of the coefficient and
transfer. For a nonempty row the torsion locus is nonempty. The
ramified alternative is kept separate. In the remaining case the
root data are required for one integral position, which may be
chosen after the existence of a position has been shown. The theorem
returns that position, its root data and a matching family whose charts
agree with the constructed charts. It does not assert existence of
the input root data or cancellation in the ramified case.

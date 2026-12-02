# Transport of arbitrary-depth Moy–Prasad groups

`MaximalUnramified.BuildingData.DepthMoyPrasadIsoTransportStatement`
concerns a group isomorphism over the maximal unramified field \(K\)
together with a compatible isomorphism between the specified maximal
split tori of two building data. The induced apartment comparison
transports `depthMoyPrasad` provided the torus depths agree and
corresponding roots are assigned the same depths. The depth functions
may take ordinary, strict, and infinite values.

The transport used here is the invariance argument at the start of
the proof of Kaletha and Prasad, Proposition 12.8.5, printed p. 462
(PDF p. 493). It uses the root and torus generators of Definition 7.3.3,
printed p. 247 (PDF p. 278), the torus functoriality of Proposition
B.10.10, and the corrected depth conventions of §1.6 in the authors'
corrections of 1 November 2024, PDF pp. 21–22.

`map_depthFiltration_comparison` uses the ordinary root filtration
transport for a based isomorphism. The strict filtration is the supremum
of the ordinary filtrations at strictly greater real depths, and taking
the image of subgroups preserves this supremum. The subgroup at infinite
depth is trivial. `map_depthTorusFiltration_comparison` uses the same
three cases, with the ordinary torus transport from functoriality of
the minimal congruent filtration. The centralizer isomorphism commutes
with the inclusions, giving `map_depthTorusImage_comparison`.

The theorem `map_depthMoyPrasad_comparison` applies these equalities to
the torus image and to the supremum of all the root subgroups.
`relativeRootsTransportEquiv` supplies the reindexing between the two
root sets. The proof uses the depth functions through their values on
the roots and zero.

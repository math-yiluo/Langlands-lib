# Invariance of the geometric Lie bounds

`anisotropicChartBounds_of_tameSplit` derives
`AnisotropicChartBoundsStatement` from the splitting-field lattice
comparison `FacetTameSplitLatticeStatement` in `FacetKPTame`. The argument
combines the centrality test for cocharacters with tame descent of a point
of the reduced building.

## A rational criterion at arbitrary height

For a chart $C$, a rational toral point $v$ and $g\in G(F)$,
`Chart.PreservesSplitBounds` means that for every rational depth $d$
and every Lie vector $X$ over a separable closure of $F$,
$$
  \operatorname{Ad}(g)X\in L_{v,d}\quad\Longleftrightarrow\quad X\in L_{v,d},
$$
where $L_{v,d}$ is given by `Chart.splitBound`.
This is the second conjunct of `Chart.fixes_iff` in `FacetModelPieces`.
It imposes no valuation-height condition.

When the chart realizes a transport and $v$ is a position for it,
`Chart.preservesSplitBounds_iff_rational` allows one to test this
equivalence on vectors over $F$. The proof adapts `fixesRational` in
`FacetFixesRationalProof`. The forward implication follows by restriction,
using `Chart.extend_smul`. For the converse, `GeometricLie.fixedEquiv`
identifies Galois-fixed vectors with rational vectors. The linear descent
lemma `FixesRational.preserve` extends forward preservation on these
vectors at all depths to every geometric vector. Applying the rational
equivalence to $g^{-1}X$ gives forward preservation for $g^{-1}$ as well.
Composition of the two geometric actions gives the identity, which yields
the reverse implication.

## Centrality and the reduced building

Choose the maximal split torus $S$ supplied by `Chart.MaxApartment`.
For each cocharacter $\nu$ of $S$, restricting chart characters to $S$
and pairing with $\nu$ gives an integral linear form $w$ on the character
lattice. By `Chart.inApartment_restrict` and
`Chart.InApartment.weight_transport`, $w$ is invariant under every tame
operator. Its extension of values to $\mathbb Q$ is a rational direction
of the transport. Every chart root belongs to `minimalRoots`, hence pairs
to zero with this direction and therefore with $w$.

By `Chart.InApartment.centralizer_eq_top` the image of $\nu$ centralizes
the group. The split torus is central by `isCentral_of_forall_cocharacter`,
and conjugacy gives the same conclusion for the maximal split torus of
any valuation building datum.

`Chart.subsingleton_reducedBuilding_of_minimalRoots` uses the geometry
of `RootFreeBuildingGeometry`. A relative root would be nonzero and yet
restrict to zero along the identity of the central split torus, by
`root_restrict_eq_zero_of_isCentral`. Thus the reduced apartment has a
single point and its reduced fixer is the rational normalizer. Centrality
puts every rational point in that normalizer. The translates of the
apartment cover the reduced building, so the building has only one point.
This extends the argument for a commutative group in
`TorusFiveAxiomConstruction` to a central maximal split torus.

## Descent of a point and invariance of its lattices

Use `bruhatTitsCompletionCertificate` to choose a valid assignment with
unramified descent. For the chart at $v$ the comparison gives a tame
Galois extension $l/F$ of ramification index $e$. Apply
`galoisBuildingAction` and use the comparison with that action. It gives
a fixed point $z=h\cdot x'$ of the reduced building over $l$. For every
$X\in\mathfrak g(F)$, `mem_map_genericAdjoint` and
`lieFiltrationOnBuilding_smul_apartmentMap` rewrite its comparison as

$$
  \operatorname{extend}(X)\in L_{v,d}
    \quad\Longleftrightarrow\quad
  X_l\in\mathfrak g(l)_{z,ed}.
$$

By `tameBuildingDescent`
the fixed point $z$ comes from the building over $F$ by a $G(F)$-equivariant
embedding. Since that building has one point, $g_l$ fixes $z$ for every
$g\in G(F)$. By `kpAdjointCompatible` and
`map_adjoint_lieFiltrationOnBuilding`, $\operatorname{Ad}(g_l)$ preserves
the lattice on the right. Extension of scalars intertwines the adjoint
actions, as follows from naturality of conjugation on the dual-number
kernel and the base change equivalence, as in `SeparableLatticeStabilizerProof`.
This proves forward preservation on rational vectors using only the
lattices over $l$. Applying this to $g^{-1}$ and $g X$ gives the reverse
implication. The rational criterion now gives the geometric assertion.

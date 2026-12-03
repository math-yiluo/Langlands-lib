# Extending the stationary-phase stalk product to every lisse open

Laumon's proof of Proposition (2.3.3.1), printed p. 161, uses vanishing of the
Fourier kernel's vanishing cycles over the lisse open to express their cohomology
as a product of stalks on the complement. This module gives the passage from
nonempty opens of lissity to arbitrary opens of lissity for the stalk product in
`StationaryPhase`. See [Laumon (1987), p. 161](https://www.numdam.org/item/PMIHES_1987__65__131_0.pdf#page=32).
The retained source is `laumon-1987-fourier-weil` with SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.

`infiniteFourierStalkFan` names the fan in the support clause of
`IsInfiniteFourierStationaryPhase`. Its vertex is the stalk of nearby cycles on
the target at infinity, and each projection is the published restriction from
that stalk to the vanishing cycles at a point outside the source open.
`InfiniteFourierSupportReductionStatement` works over a finite field `k` with a
prime `ℓ` different from its characteristic, a nontrivial additive character
`ψ : AddChar k (PadicAlgCl ℓ)`, and a bounded constructible complex `K` on the
source affine line with `Profinite.padicAlgClRingObj ℓ` coefficients. It assumes
`InfiniteFourierChartAcyclicityStatement` and the limit property of the stalk fan
for `K` on every nonempty open where all of its cohomology sheaves are lisse.
It concludes the vanishing and the limit property for `K` on every such open,
including the empty open.

`infiniteFourierSupportReduction` chooses a nonempty open of simultaneous
lissity using `exists_isAdicLisseSheaf_curveCohomologySheaf`. Its union with the
given open is again lisse for each cohomology sheaf, by Zariski locality of
lissity. The lemma `monotone_infiniteFourierLisseSpecialOpen` gives the inclusion
of the corresponding opens on the special fibre. Thus the complement of the
union indexes a subfamily of the original stalks. Any point omitted by this
subfamily lies over the larger open, since the spectrum of the strict residue
field has a single point. Its stalk vanishes by chart acyclicity and
`isZero_leftDerivedUpperStar_of_range_subset`.

`Fan.IsLimit.of_isZero_outside_range` supplies the product universal property.
It restricts a fan to the smaller index family and uses its limit lift. The
projection identity at every remaining factor follows from uniqueness of
arrows into a zero object. The smaller family's projections suffice to prove
uniqueness of the lift.

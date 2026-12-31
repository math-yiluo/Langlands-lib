# Field descent of normalized chart coordinates

`Langlands.Endoscopy.Weighted.Facet.facetChevalleyDescent` proves
`FacetChevalleyDescentStatement` from `FacetChevalleyLieCoordinates`.
Let $K=F^{\mathrm{sep}}$ and let $j:l\to K$ be the supplied embedding of
the finite Galois extension. Under the good characteristic and rank bounds,
normalization by the given words, compatibility of valuations, rationality
of the chart and the Galois hypothesis on its torus, the proof constructs
`ChevalleyLieCoordinates` on $G_l$. Each root factor has local field order
zero. For every toral coordinate $X$ and every family $z$ of root coefficients,
the expansion satisfies

$$
  \operatorname{lieAlongEmbedding}_{j}(c.\mathrm{expand}(X,z))
    = C.\mathrm{expand}(j\circ X,\ a\mapsto j(z_a)).
$$

## The labelled torus over the given field

Use $j$ for the $l$-algebra structure on $K$. The extension $K/l$ is Galois
by the tower property, and $K$ is infinite. `towerPoint` compares points of
$(G_l)_K$ with points of $G_K$ by the tower isomorphism. Projecting to $G$
twice gives the same morphism as projecting once after that isomorphism,
by `towerBaseChangeIso_hom_fst`.

The chart torus inclusion in $G_K$ is the pinned inclusion followed by the
inner automorphism associated with the chart conjugator. In
`Chart.exists_chartIso`, compose this automorphism with the inverse tower
isomorphism. The resulting isomorphism $f:G_K\to (G_l)_K$ carries the pinned
torus to a map whose projection on $K$-points is `C.point`. The proof
cancels the inverse tower isomorphism in the square of group schemes and
then evaluates the square using `Chart.point_eq`.

In `Chart.exists_matchesTorus`, every $l$-automorphism of $K$ restricts to
an $F$-automorphism fixing $j(l)$ pointwise. `labelsAlongTower` applies
naturality of the affine point equivalence to turn the assumed Galois rule
into the hypothesis of `Chart.exists_labelledPinning` from
`FacetLabelledPinningDescent`. It uses the chart's nonzero pinned weight
vectors for the geometric root lines. Applying naturality again to the
extension of an $l$-point gives `Chart.MatchesTorus` for the resulting
pinning and its integral coordinates. This retains the original indexing
by $D.X$ and $R$.

## From the torus to the expansion

`Chart.MatchesTorus.exists_tangent` in `FacetLabelledTangent` compares toral
tangents by evaluating the matched characters on dual numbers. For each
root, `Chart.MatchesTorus.exists_root` in `FacetLabelledTorus` uses
`C.RationalOver j` and separation of weights to obtain a vector over $l$
whose image is precisely `C.root a`.

Finally `Chart.exists_chevalleyLieCoordinates` in `FacetPinnedRootUnits`
uses those vectors to pin the simple roots for the transported base. Its
matrix comparison uses normalization, the good characteristic and rank
bounds and the valuation extension to give order zero for all root factors.
The toral comparison and the individual root equalities combine by
additivity and semilinearity along $j$ to give the displayed identity on
all coefficient tuples.

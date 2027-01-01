# Lie lattices of a normalized chart by descent from its field of rationality

`facetKPLattice` proves `FacetKPLatticeStatement` of `FacetKP`. At a
position of a normalized chart, one point of the reduced building realizes
the chart's rational split bounds as Moy–Prasad Lie lattices at every
rational depth. The proof constructs a split maximal torus and a fixed
building point over the same tame extension.

## One field for the torus and the building point

Write $G=C.G$ and $K=F^{\mathrm{sep}}$. For the chart realizing the given
transport, `facetTameSplitField` in `FacetTameSplitFieldProof` gives a
finite Galois extension $l/F$, a valuation extending that of $F$, a
ramification index $e$ prime to the residue characteristic, an embedding
$j:l\hookrightarrow K$ over $F$, and `C.RationalOver j`. By the definition
in `FacetTameSplitPoint`, automorphisms fixing $j(l)$ act componentwise
on toral tangent coordinates and fix the chart's root vectors.

`Chart.RationalOver.hasSplitMaximalTorus` uses both parts of this rationality.
Under `WaldspurgerGood`, the rank bound and `C.Realizes t`,
`Chart.RationalOver.torus` in `FacetRationalTorus` gives the Galois rule
on all character values of the chart torus. Its proof uses the tangent
rule to detect the trivial action on the character lattice. With this
Galois rule, full rationality, normalization by the words, the two bounds
and the valuation extension, `facetChevalleyDescent` in
`FacetChevalleyDescentProof` gives coordinates $c$ on $G_l$. The split
pinning `c.p` provides the torus, its inclusion in $G_l$, and the proofs
`isSplitTorus` and `isMaximalTorus`. These four fields give precisely
`HasSplitMaximalTorus` of `Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal`.
The clause fixing root vectors alone would lose the tangent rule used here.

Choose the action $\rho$ from `galoisBuildingAction` and use validity
of the assignment for the apartment axioms upstairs. Apply
`facetTameSplitPoint` in `FacetTameSplitPointProof` to the given position
and **the same** $l,e,j$ and proof of rationality. It gives a $\rho$-fixed
point $y'=h\cdot x'$ and, simultaneously for every rational $d$ and
$X\in\mathfrak g(F)$, the equivalence
$$
  C.\mathrm{splitBound}(v,d,X_K)
    \iff \operatorname{Ad}(h^{-1})X_l\in\mathfrak g(l)_{x',ed}.
$$
Here apartment points are identified with their images in the building,
$X_K$ is the geometric extension and $X_l$ is given by
`GenericLie.baseChangeMap` after applying `GenericLie.equiv` in reverse.

## Descent of the point and the lattices

The range of the embedding $\iota$ from `tameBuildingDescent` is the fixed
set of $\rho$. Choose $y$ with $\iota(y)=y'$ and write $y=g\cdot x$ by
`exists_smul_apartmentMap`. Both choices precede the quantifiers over $d$
and $X$. Apply `kpAdjointCompatible` over each field, using the supplied
apartment axioms downstairs. The equivalence above continues as
$$
\begin{aligned}
 \operatorname{Ad}(h^{-1})X_l\in\mathfrak g(l)_{x',ed}
 &\iff X_l\in\mathfrak g(l)_{\iota(y),ed}\\
 &\iff X\in\mathfrak g(F)_{y,d}\\
 &\iff \operatorname{Ad}(g^{-1})X\in\mathfrak g(F)_{x,d}.
\end{aligned}
$$
For the outer equivalences `lieFiltrationOnBuilding_smul_apartmentMap`
expresses each translated lattice as an adjoint image, and
`mem_map_adjoint_iff` in `FacetKPTame` moves the inverse adjoint onto the
vector.

For the middle equivalence, apply `kpLieTameDescentSplit` from
`FacetKPTameSplitProof` in reverse at $y$ and the real image of $d$,
using the split maximal torus constructed above. In that theorem the
positive-depth comparison `kpLieTameDescentPositiveDepthSplit` uses
`tameLiftedGroupsSplit`, whose torus calculation `splitWeilTorusDepth`
requires a split upper torus. Periodicity treats every depth by multiplying
the vector by a power of a uniformizer of $F$. This shifts the two depths
by $n$ and $en$, respectively, with $n$ chosen so that $d+n>0$.
Thus the same $x$ and $g$ give `Chart.KPLatticeAt` even at zero and
negative depths.

## Mathematical sources

The fixed-point identification is Kaletha and Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), §12.9.1 and Theorem 12.9.2, pp. 463–464,
implemented in `Langlands.Geometry.Building.TameDescent.TameBuildingDescentProof`.
The Lie lattices and their transport are as in §§13.3.1 and 13.3.3–13.3.4,
pp. 470–471, implemented in `FacetKP` and `FacetKPAdjointCompatibleProof`.
The restriction on the upper group matters for a scaled-depth comparison.
See [the wild norm-one torus calculation](../../../notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md)
for the issue with applying Proposition 12.9.4 to scaled depths without a splitting hypothesis.
The common-field construction is a deduction from the chart and pinning
results named above. Short facet module names are relative to
`Langlands.Endoscopy.Weighted`.

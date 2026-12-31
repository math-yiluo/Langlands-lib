# A Galois-fixed point realizing the split bounds

`Langlands.Endoscopy.Weighted.Facet.facetTameSplitPoint` proves
`FacetTameSplitPointStatement` from `Langlands.Endoscopy.Weighted.FacetTameSplitPoint`.
Let $G=C.G$ and let $j:l\hookrightarrow F^{\rm sep}$ realize the given tame
Galois extension over which the normalized chart $C$ is rational. Write $e$
for its ramification index. For each allowed building action $\rho$ and
choice of apartment axioms, there are an apartment point $x'$ and $h\in G(l)$
such that $y=h\cdot\operatorname{apartmentMap}(x')$ is fixed by $\rho$ and
$$
 C.\mathrm{splitBound}(v,d,\operatorname{extend} X)
 \quad\Longleftrightarrow\quad
 \operatorname{Ad}(h^{-1})X_l\in\mathfrak g(l)_{x',ed}
$$
for all $d\in\mathbb Q$ and $X\in\mathfrak g(F)$. Here $X_l$ denotes Lie
algebra base change to $l$.

## Proof

`facetTameSplitFullLattice_of_chevalley` in `FacetChevalleyLieCoordinates`
combines two facts. `facetChevalleyDescent` in `FacetChevalleyDescentProof`
gives pinned coordinates over $l$ whose expansion agrees with the chart
after applying $j$. `kpSplitChevalleyLattices` in
`FacetChevalleyLieCoordinatesProof` gives the Lie lattices in these coordinates.
The valuation on $l$ scales the chart valuations by $e$, so the split formula
uses position $ev$ and depth $ed$. For $a\in R$ with root character $\alpha_a$,
the bound becomes $ed-(ev)(\alpha_a)=e(d-v(\alpha_a))$ by `rootDepth` in
`FacetChart`. This identifies the lattices for **every**
$Y\in\mathfrak g(l)$ by applying the chart bounds to $j_*Y$.

`facetTameSplitPoint_of_fullLattice` in `FacetTameSplitFullLattice` applies
`facetTameSplitFixedPoint_of_fullLattice` with `kpLieGaloisTransport` from
`FacetKPLieGaloisTransportProof`. For $\sigma\in\operatorname{Gal}(l/F)$,
transport carries the lattice at $y$ to the lattice at $\rho(\sigma)y$.
Lifting $\sigma$ along $j$ and using the position condition shows that the
chart bounds are invariant. Taking $d=q/e$ gives equality of the two full
lattices at every rational depth $q$. By `kpLatticePoint` in
`FacetKPLatticePoint`, this forces $\rho(\sigma)y=y$. The reduction then
writes the fixed point as an apartment translate and specializes to $Y=X_l$,
using `lieAlongEmbedding_baseChangeMap` to identify $j_*X_l$ with the
geometric extension of $X$.

All module names above are relative to `Langlands.Endoscopy.Weighted`.
The lattice description underlying the split formula is that of Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §§13.3.1 and 13.3.3,
pp. 470–471, as detailed in `FacetTameSplitPoint.md`. The fixedness argument
is the deduction from lattice equality in `FacetTameSplitFullLattice`.

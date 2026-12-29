# Recovering the split point from the lattices over the splitting field

The module `Langlands.Endoscopy.Weighted.FacetTameSplitFullLattice` states two
inputs and proves `facetTameSplitPoint_of_fullLattice`, which derives
`FacetTameSplitPointStatement` from them. The point lies in the reduced
building. The key is to compare lattices on the whole Lie algebra over the
extension before restricting to vectors defined over the ground field.

## Two statements

Both statements use a valid `KPBuildingAssignment` satisfying unramified
descent at every field and connected reductive group in its domain. Let
$l/F$ be a finite Galois extension of nonarchimedean local fields with
`IsValuationExtension F l`. Take the apartment axioms for the datum over $l$.

* `KPLieGaloisTransportStatement` concerns a connected reductive $F$-group
  $G$ and an action $\rho$ of $\operatorname{Gal}(l/F)$ on the building of
  $G_l$ by building isomorphisms satisfying
  $\rho(\sigma)(g y)=\sigma(g)\rho(\sigma)y$. Given adjoint compatibility
  for `kpLieFiltration`, the assertion for each building point $y$, real
  depth $s$, vector $Y\in\operatorname{Lie}(G_l)(l)$ and automorphism
  $\sigma$ is
  $$
    Y\in\mathfrak g(l)_{y,s}
    \quad\Longleftrightarrow\quad
    \sigma Y\in\mathfrak g(l)_{\rho(\sigma)y,s}.
  $$
  Here `Lie.baseChangeGaloisEquiv` acts on coefficients via the comparison
  of the Lie algebra of the base change with the Lie algebra evaluated at
  $l$. This statement does not require a chart.
* `FacetTameSplitFullLatticeStatement` has the chart hypotheses of
  `FacetTameSplitPointStatement`. The chart $C$ is normalized by words and
  realizes a transport for which $v$ is a position. The assumptions include
  `WaldspurgerGood N (ringChar k)` for the finite field $k$ and
  $\operatorname{rank}_{\mathbb Z} D.X\le N$. Take a ramification index $e$
  prime to the residue characteristic and an embedding $j:l\to F^{\rm sep}$
  over which $C$ is rational in the sense of `Chart.RationalOver`.
  The assertion gives an apartment point $x'$ and $h\in G(l)$ such that
  for every $d\in\mathbb Q$ and $Y\in\mathfrak g(l)$,
  $$
    C.\mathrm{splitBound}(v,d,j_*Y)
    \quad\Longleftrightarrow\quad
    \operatorname{Ad}(h^{-1})Y\in\mathfrak g(l)_{x',ed}.
  $$
  Here $G=C.G$ and `lieAlongEmbedding` is $j_*$, the comparison
  `Lie.kernelBaseChangeLinearEquiv` followed by `lieKernelMapLinear` for $j$.
  This assertion makes no choice of building action.

## Proof of the reduction

`facetTameSplitFixedPoint_of_fullLattice` takes adjoint compatibility as a
hypothesis. Take $x'$ and $h$ from the second statement and put
$y=h\cdot\mathrm{apartmentMap}(x')$. By
`lieFiltrationOnBuilding_smul_apartmentMap` the lattice at $y$ is the
image of the apartment lattice by $\operatorname{Ad}(h)$. Applying
$\operatorname{Ad}(h^{-1})$ tests membership in that image by the
multiplication and identity laws of the adjoint action.

For $\sigma\in\operatorname{Gal}(l/F)$ use the algebra structure given
by $j$ and `AlgEquiv.liftNormal` to obtain $\tau$ on $F^{\rm sep}$ with
$\tau j=j\sigma$. Functoriality of `Lie.kernelCoefficientMap_comp` gives
$j_*(\sigma Z)=\tau(j_*Z)$. The hypothesis on the position and
`Chart.Realizes.position_iff` give invariance of every split bound under
$\tau$. Since $e\ne0$ by tameness, write each rational depth $q$ as
$e(q/e)$. For an arbitrary vector, write it as $\sigma Z$ by surjectivity.
The first statement identifies its membership at $\rho(\sigma)y$ at depth
$q$ with membership of $Z$ at $y$. The second statement at $q/e$ and
invariance identify this with membership of $\sigma Z$ at $y$. Thus
`kpLatticePoint` gives $\rho(\sigma)y=y$.

`facetTameSplitPoint_of_fullLattice` applies this result with
`kpAdjointCompatible` and writes the resulting fixed point as a translate
of an apartment point by `exists_smul_apartmentMap`.
Then `lieAlongEmbedding_baseChangeMap` identifies the image under $j_*$
of the scalar extension of a rational vector $X$ with `GeometricLie.extend`
of $X$. Indeed the base change comparison cancels its inverse and
$j\circ(F\to l)$ is the given map $F\to F^{\rm sep}$. Specializing the
full lattice equality at the fixed point to this vector and testing
membership by the inverse adjoint action gives the rational lattice equality.

## Mathematical origin

These are internal formulations of the two ingredients in the explanation
of `FacetTameSplitPointStatement` in `FacetTameSplitPoint`. For the action
on the building see T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Axiom 4.1.17 and §9.2.1. The transport statement expresses
compatibility with the Lie lattices of §13.3.1. The full lattice statement
uses the split description of §13.3.3 (printed pp. 470–471 for §§13.3.1–3).
The root coefficient bound in `FacetBase` is $d-v(a)$ and the toral bound
is $d$ in the extended ground field valuation. Conversion to the normalized
valuation of $l$ multiplies these bounds by $e$. The module proves the
reduction and the coefficient identities only. Neither input is asserted
to be a verbatim theorem of that source.

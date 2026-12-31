# Rational split bounds over a tame splitting field

`Langlands.Endoscopy.Weighted.Facet.facetTameSplitLattice` proves
[`FacetTameSplitLatticeStatement`](FacetKPTame.lean). The proof applies
[`facetTameSplitLattice_of_fieldPoint`](FacetTameSplitPoint.lean) to two
results about the same chart $C$.

First, [`facetTameSplitField`](FacetTameSplitFieldProof.lean) uses the
realization of the transport to choose a finite tame Galois extension
$l/F$ in the Kummer tower, its ramification index $e$, and an embedding
$j\colon l\hookrightarrow F^{\mathrm{sep}}$. The root clause of
`Chart.RationalOver` says that every automorphism over $F$ fixing $j(l)$
pointwise fixes each chart root vector.

The reduction passes the full `Chart.RationalOver` proof, including its
toral clause, to [`facetTameSplitPoint`](FacetTameSplitPointProof.lean).
Thus the field is chosen before the Galois building action. For each
allowed action and choice of apartment axioms, this theorem gives an
apartment point $x'$ and $h\in G(l)$ for which
$h\cdot\operatorname{apartmentMap}(x')$ is Galois-fixed. For this single
pair, every rational depth $d$ and every $X\in\mathfrak g(F)$ satisfy

$$
 C.\mathrm{splitBound}(v,d,\operatorname{extend}X)
 \quad\Longleftrightarrow\quad
 \operatorname{Ad}(h^{-1})X_l\in\mathfrak g(l)_{x',ed}.
$$

Here $X_l$ is the Lie algebra base change of $X$. The factor $e$ converts
depths from the normalization over $F$ to that over $l$.

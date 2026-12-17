# Real measures for a nonstandard Levi pair

Halleck-Dubé, Remark 17.7, p. 173, uses compatible real measures for
nonstandard pairs, including on the induced relative spaces. The following
linear algebra spells out that choice in one Euclidean space.

For a based datum $D$ use
$\operatorname{Hom}_{\mathbb Q}(X^*(T)_{\mathbb Q},\mathbb R)$ for the
real cocharacter space. `realPush` is precomposition with $\psi^*$.
`realFrame` gives coordinates from a rational basis of the character space.
For the measure comparison one may choose **any** frame $e$ from a
finite-dimensional Euclidean space $V$ to the first real cocharacter space.
The second frame is $d=\psi_*\circ e$. In particular an invariant metric
on the first side can be used by choosing an orthonormal frame for it.
The basis choice in `realFrame` need not give an invariant metric.

In these coordinates `geometricFlat` is the common kernel of the Levi
roots and `fixedFlat` is its subspace fixed by the common finite monodromy
action. For $M\subseteq L$, `relativeFlat` is the flat of $M$ intersected
with the orthogonal complement of the flat of $L$. This is the convention
of `LeviSpaces.relative`. `pairedProjectedWeight` takes a finite family in the
ambient space, projects it orthogonally to a subspace and uses `arthurWeight`
with the induced Euclidean volume there.

`PairedWeightSpacesStatement` gives the evaluation formula for $d$, including
agreement with $\psi_*$ on rational cocharacters via the pairing. For every
paired Levi it gives equality of the geometric and fixed flats in $V$.
It gives equality of the relative subspaces, the projected hull volumes
for families transported by `realPush`, and `GMFamily.measureFactor` for
any three corresponding relative spaces. These last equalities hold even
for subsets without nesting, using the given subspace formulas. Their
interpretation as relative weights and splitting factors uses the usual
Levi inclusions. This compares measures on real spaces. It does not assert
that the Iwasawa heights of arbitrary points from two different groups give
transported families.

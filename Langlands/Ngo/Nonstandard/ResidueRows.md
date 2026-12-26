# Residue Galois action in perverse coordinates

Fix a point $x$ of a scheme with Noetherian underlying space. The representation
`totalResidueRepresentation` is the direct sum of the residue Galois actions on
the ordinary stalks of a bounded constructible complex. For a family $B_n$ in
the perverse heart, `rowResidueRepresentation` takes the direct sum over $n$
of the actions on $H^m(B_n)_{\bar x}$ at fixed $m$.

For coordinates satisfying `StalkRowCoordinates`, the inclusion and projection
of each row are equivariant. To check the inclusion, take one cell in column
$n$ and row $-j$. The inverse shift isomorphism from the cell to a stalk in
degree $n-j$ comes from an isomorphism of ordinary cohomology sheaves. Galois
naturality applies to it and to the ensuing inclusion of the shifted summand.
Additivity gives the result on the row. Applying additivity again, now over
rows, gives equivariance of the inverse coordinate isomorphism and hence the
projection formula. The maps of rows induced by perverse morphisms are
equivariant term by term.

`residue_cap_block` uses `SupportCapBlock` to express the operator on a support
summand as an inclusion into the total stalk, a cap operation and a projection.
Consequently the identity $g(w\cap z)=(gw)\cap(gz)$ for the total stalk
implies the corresponding identity on the support row.

At a generic point of the support, `IsSupportSummand.residue_specialization`
combines this result with semisimplicity from `StratumResidue` and the
intermediate extension criterion for row specialization. It assumes the
splitting and retract data, the cap identity on the total stalk, a compatible
strict local Tate specialization with split fixed image and a common
intermediate extension realizing the relevant intertwiners and caps. It
uses the absolute residue Galois group for the generic action. This is a
derived comparison for Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§7.6–7.7, in particular the proof of Proposition 7.7.4, pp. 129–131.

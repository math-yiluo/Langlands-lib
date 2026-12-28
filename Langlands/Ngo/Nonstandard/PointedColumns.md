# Geometric quotients and columns for pointed support

This module gives a conditional criterion in the setting of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§7.4–7.7, for use
with the stable support argument of Theorem 7.8.3. It follows the variant
in `DerivedPointed` with generic points on both supports. In §7.7.2
Ngô takes the smaller point over a finite-field point. The product
comparison with lifts at an ambient generic point is an extra input
here, even when the other support lies strictly above it.

## Geometric data

Work over a scheme $X$ with Noetherian underlying space and a prime
$\ell$. Let $c:H\otimes A\to A$ act on the ambient complex and let $C$
be a retract of $A$. `HasPointedColumnModels` takes a smooth commutative
group scheme $G$ of relative dimension $d$ with geometrically connected
fibres and a single alternating coefficient pairing on
$T=\mathcal H^{-1}(H)$. For every choice of generic points $x_i$ and
support parameters for the supports of $C$ meeting the open, it requires
geometric Chevalley quotients $a_i:G_{\bar x_i}\to M_i$ with $M_i$ of
dimension $d-\delta_i$ (natural subtraction). The residue characteristics
must differ from $\ell$. The full rational Tate spaces in the prescribed
coordinates give the stalks of $T$ and the fibre forms must be Tate
polarizations.

Use the maps $q_i$ induced by $a_i$ in these coordinates. Require the
stalk product model using $q_i$ and a cap neighbourhood at each point.
For each strict inclusion $i<t$ and each realization of the summand on
the larger support, take polarized local columns for $q_i,q_t$ in
degree parameter $z_t=\dim t$. This includes local geometric data as in
`HasPolarizedColumns`. Its pairing and group scheme need only satisfy
the stated comparisons there. Also require a weighted affine model at
$x_t$ for each perverse sum and corresponding stalk row coordinates.
No action on the rows is specified in these data.

## Construction

`HasPointedColumnModels.products` applies `geometricChevalleyTate` to
obtain finite dimensionality and rank $2(d-\delta_i)$ for the abelian
Tate spaces. Exactness and the polarization radical give
`IsPolarizedResidueQuotient.of_chevalley`. Lean transports these facts
along the linear equivalence to a universe lift of each Tate space.
For any exterior actions satisfying the hypotheses of
`HasPointedProductModels`, the affine weight comparison kills the
affine block in row $-z_t$. Under `StrictLocalCapStatement` the two
stalk coordinates, generator lifts, equivariant inclusions and support
blocks now give the strict chart by `HasPolarizedColumns.chart`.

Over the geometric base of a separated finite-type scheme over a finite
field of characteristic different from $\ell$,
`PerverseAction.HasStableProductModels.of_columns` applies this
construction to every retract realizing the trivial character with the
specified corrected projector. It assumes a common derived cap map
commuting with the lifts of the component action. This supplies the
product hypothesis of `PerverseAction.hasStableSupportGeometry_of_products`.
The other hypotheses of that theorem and the realization of these
models for the Hitchin fibration are separate geometric requirements.

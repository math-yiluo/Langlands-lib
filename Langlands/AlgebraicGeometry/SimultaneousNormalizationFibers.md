# Finiteness and base change of simultaneous normalizations

`Langlands.AlgebraicGeometry.simultaneousNormalizationFibers` proves
`SimultaneousNormalizationFibersStatement` from the predicates in
`Langlands.AlgebraicGeometry.SimultaneousNormalization`. Write $p=y\circ\xi$
for the smooth proper map from $Z$ to $S$. The isomorphism open $U\subseteq Y$
meets every fibre of $y$ densely. The main step is to show that
$\xi^{-1}U$ meets every fibre of $p$ densely as well. The proof allows
isolated points in the fibres and does not assume a Noetherian base.

## Density and isolated points

Two observations concern the target family. First, `dense_baseChange`
transports fibrewise density of an open under any base change of a locally
finite type morphism. The new fibre maps to the old one by scalar extension
along a residue field extension. This flat map sends generic points to
generic points. The old fibre is locally Noetherian, so its generic points
belong to the given dense open. This puts all generic points of the new
fibre in the pulled-back open, proving density. Also, `generic_mem` shows
that a fibrewise dense open contains every generic point of the total
space, since such a point is generic in its own fibre.

Second, $y$ is geometrically reduced (`geom_red`). Indeed $y$ is smooth
on $U$ by the isomorphism there. Each reduced residue-field fibre has a
dense smooth open, so the criterion
`geometricallyReduced_iff_exists_dense_open_smooth` applies fibre by fibre.
Projectivity gives properness of $y$.

Suppose $v\in Y$ is a point where $y$ is quasi-finite. We claim that
every specialization $w$ of $v$ in $Y$ belongs to $U$ (`specialization_mem`).
Take an affine open $T$ of the reduced closure of $v$ containing the lift
of $w$. It is integral and its generic point maps to $v$. The map $T\to Y$
gives a section $e$ of the pullback $f:Y\times_S T\to T$, and $f$ is
quasi-finite at the generic point of the section.

The section has open image (`open_section_of_generic_isolated`). To see
this, first obtain local finite presentation of the flat proper map $f$.
Generic finite presentation gives it over a dense open. Choose a nonempty
affine open inside that open. It is retrocompact and schematically dense
in $T$, so the flat finite presentation theorem from
`FinitePresentationFromDenseOpen` extends the property to all of $T$.
Now `SectionComponent.flatFinitePresentationOpenness` makes the union
of the connected components of the fibres meeting $e$ open. In the
generic fibre, the section point is clopen by quasi-finiteness and
constitutes its entire connected component. By flatness, every point of
the open union generalizes to a point in the generic fibre, still in the
union. Thus it specializes from the section, whose image is closed by
separatedness. The union equals the image. In the fibre over the lift of
$w$, this open image must meet the pullback of $U$ by fibrewise density.
Its unique point there maps to $w$, proving the claim.

## Excluding a contracted component

Fix $s\in S$. Suppose a generic point $x$ of $Z_s$ maps outside $U$ and
write $z$ for its image in $Z$. The image of $x$ in $Y_s$ is a closed
point by `closed_compl` of `SimultaneousNormalizationDimension`, since
$Y_s$ is Noetherian of dimension one. Hence $\xi$ is constant on the
image in $Z$ of $C=\overline{\{x\}}\subseteq Z_s$. Smoothness over the
residue field gives normality of $Z_s$. Its stalks are domains, so its
irreducible components are open as well as closed.

Consider the Stein factorization $Z\xrightarrow{q} B\to S$ of $p$, with
$q$ given by `p.toNormalization`. Its fibre over $q(z)$ is connected and
lies over $s$. The fibre inclusion $Z_s\to Z$ is a topological embedding.
The lifted connected set contains $x$ and therefore lies in the clopen
set $C$ (`stein_fiber_lifts`). Consequently $\xi$ is constant on the
whole fibre of $q$ through $z$.

Choose a generic point $\eta$ of $Z$ specializing to $z$. We show that
$y$ is quasi-finite at $\xi(\eta)$ (`generic_isolated`). Birationality
makes $\xi(\eta)$ a generic point of $Y$, so it has no proper generalization.
Any specialization of it over the same base point lifts by closedness of
$\xi$ to a specialization $w'$ of $\eta$. Integrality of $B\to S$ gives
$q(w')=q(\eta)$ by incomparability.

Choose an affine open $V$ about $\xi(z)$. Since $q$ is closed and its
fibre through $z$ maps into $V$, there is an affine neighbourhood $W$ of
$q(z)$ whose inverse image maps into $V$. Both $\eta$ and $w'$ belong to
$q^{-1}W$. The map from $q^{-1}W$ to $V$ factors through its affinization.
The latter is integral over $W$ by universal closedness of $q^{-1}W\to W$.
Incomparability again identifies the two points in the affinization,
so $\xi(w')=\xi(\eta)$. With no proper specializations or generalizations
in its fibre, $\xi(\eta)$ satisfies the isolated point criterion for
quasi-finiteness. The earlier specialization claim then gives $\xi(z)\in U$,
a contradiction. This proves `source_dense`.

## The three conclusions

* On every residue-field fibre the induced map is an isomorphism over
  the pullback of $U$, now dense on both sides. By `finite_preimage` in
  `SimultaneousNormalizationDimension`, it has finite set-theoretic fibres.
  For $a\in Y$, every point over $a$ lifts to the fibre over the canonical
  point of $Y_{y(a)}$ represented by $a$. Thus $\xi$ has finite fibres,
  hence is locally quasi-finite. Properness makes it finite.
* For any $T\to S$, `bc_square` identifies `normalizationBaseChange` as a
  pullback of $\xi$. The isomorphism on the open pulls back, and density
  on both sides persists by `dense_baseChange`. Since the opens contain
  all generic points, `isBirational_of_isIso_morphismRestrict` gives
  birationality. Properness and smoothness of the indicated maps follow
  by base change.
* Over a geometric point, finiteness pulls back and the smooth source over
  the field is regular, hence normal. The open is dense on both sides,
  giving precisely `IsCurveNormalization`. This last argument works over
  any field mapping to the base.

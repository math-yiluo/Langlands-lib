# Tori in the neutral norm and difference presentations

`Langlands.Ngo.Hitchin.inducedNeutralTori` proves a fibrewise fact used
in the lifting problem `InducedNeutralLiftsStatement`. For a field point
of the étale open with simply transitive geometric fibres, `ToricFibre`
says that the source, target and full kernel of a homomorphism become
tori over that field. The theorem gives this for both `A.norm` and
`A.diff`. The argument extends the construction on a single sheet in
`RegularNormFibresProof` to all translates and uses no invertibility
assumption on the order of the deck group.

## Coordinates from a sheet

Let $V$ be a test scheme over the open, with a lift $l$ to the cover.
Write $B=(\Gamma(V,\mathcal O_V)^\times)^I$, and let $r:K(V)\to B$
evaluate the units of the $I$ coordinates along the sheet defined by $l$.
Use the **induced** action, which includes the given action on the lattice,
to form the homomorphism
$$
  c:K(V)\longrightarrow B^G,\qquad c(z)(g)=r(g\cdot z).
$$
Then $c(h\cdot z)(g)=c(z)(gh)$.

To see injectivity, `value_translate` evaluates $z$ on the translate
of $l$ by $g$ by applying the lattice matrix of $g$ to $c(z)(g^{-1})$.
This follows by writing $z=g\cdot(g^{-1}\cdot z)$ and using
`sheetValue_inducedAction`. Evaluation commutes with restriction.
Thus equality in these coordinates persists after base change, and
`DeckTransitive.hom_ext` gives equality on any sheet after any such
base change. The criterion `power_sheet_ext` gives equality in $K(V)$.

The chosen sheet is open and closed by étaleness and separatedness.
Extending each unit by one off the sheet produces a point whose
identity coordinate is prescribed and whose other coordinates are one.
Indeed, geometric freeness makes the nonidentity translates disjoint
from this sheet, and the lattice matrix sends the tuple of ones to
itself. Translating these points by $g^{-1}$ and multiplying over $g$
gives any prescribed tuple. This proves `orbit_bijective`.

## Lifting points

The neutral norm lifts points by `UnitRestriction.fixedNorm_lift`
followed by cancellation of the neutral inclusion. For the difference
map, view a point of its target in $K(V)$ as a point $z$ with
$\prod_g g\cdot z=1$. Choose $y_g$ with $c(y_g)$ equal to one off the
identity and with $c(y_g)(1)=c(z)(g^{-1})$. Then
$$
  \prod_g y_g=1,\qquad \prod_g g\cdot y_g=z.
$$
The first equality follows by evaluating the norm at the chosen sheet
and reindexing by inversion. For the second, only $g=i^{-1}$ contributes
to the coordinate at $i$, giving exactly $c(z)(i)$. Thus the point of
$W(V)$ with coordinates $y_g$ has image $z$ under the product of the
differences $(g\cdot y_g)/y_g$. Cancelling the two inclusions gives the
desired lift to the original presentation.

## Splitting over an algebraic closure

Over an algebraic closure of the given field, choose a lift of the
field point by surjectivity and local finite type of the cover. It
induces compatible sheets for every test scheme over the closure.
The natural coordinate equivalences above identify $K$ with a split
torus by `isoOfPointModels`, and taking the $G$-indexed power gives the
same conclusion for $W$. The two neutral targets are smooth connected
closed subgroups of the split $K$ on this fibre. Such a subgroup is
diagonalizable with finitely generated character group. Smoothness and
connectedness give freeness by `Diagonalizable.free_of_smooth_connected`,
so choosing a basis exhibits a split torus.

For either presentation $q$, lifting the universal target point supplies
a section $s$ of schemes over the closure. The map
$$
  h\longmapsto s(1)s(q(h))^{-1}h
$$
retracts the source onto the full kernel. In particular the kernel is
connected. It is smooth by pullback of the smooth map $q$ along the
identity section, and closed in the source since the target is affine.
The same diagonalizability argument splits this kernel. The comparison
`kernelBaseChangeIso` identifies it with the base change of the original
kernel. Finally `baseChangeCompIso` shows that the chosen algebraic
closure witnesses all the required torus properties over the given field.

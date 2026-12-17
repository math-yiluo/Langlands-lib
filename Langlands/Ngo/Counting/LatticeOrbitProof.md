# Freeness and the geometric fibres of a discrete quotient

`Langlands.Ngo.Counting.latticeOrbit` proves `LatticeOrbitStatement` from
`Langlands.Ngo.Counting.LatticeOrbit`. Write $D \to G$ for the given étale
subgroup over the finite field $k$ and $X$ for the scheme on which $G$ acts.

## From finite fields to freeness on all tests

For a locally finite type $k$-scheme $Z$ and a fixed finite extension $F/k$,
only finitely many $F$-points of $Z$ land in a given quasi-compact subset.
`LatticeOrbit.finite_points_in_compact` covers the subset by finitely many
affine opens. Each point factors through one of the opens because
$\operatorname{Spec} F$ has just one point. On each open the finiteness
follows from `FiniteFieldPoints.finite_ringPoint`.

Suppose $g \in G(F)$ fixes $x \in X(\bar k)$ after extension along a chosen
embedding $F \hookrightarrow \bar k$. Each power $g^n$ still belongs to
$G(F)$ and fixes $x$ after extension. The stabilizer pullback over $x$
therefore contains a lift of each of these geometric points. Its image in
$G$ is quasi-compact by hypothesis, so the preceding finiteness result
applies to all the powers at once. Hence $g$ has finite order.

Now take a closed point of the stabilizer scheme for the restricted action.
Its residue field $F$ is finite since this scheme is locally of finite type
over $k$. The point gives $d \in D(F)$ fixing a point of $X(F)$. Applying
the power argument to the image of $d$ in $G(F)$ and using monicity shows
that $d$ has finite order over $\bar k$. Torsion-freeness makes it the
identity there. Thus the stabilizer projection to $D$ sends every closed
point into the image of the unit section.

The unit section is an open immersion since $D$ is étale. Every point of the
restricted stabilizer specializes to a closed point, so the inverse image of
this open contains the whole stabilizer. `eq_one_of_range_subset_unit`
factors the projection through the unit section, giving equality of morphisms
even on nonreduced tests. If $d$ and $e$ act alike on a test point, then
$e^{-1}d$ fixes it and hence equals the identity.

## The quotient and its fibres

`LatticeOrbit.quotient_geometry` works for a free action of an étale group
scheme over any base. Uniqueness of the fppf sheaf coequalizer identifies
the given quotient with the canonical one compatibly with the quotient
map. This gives a `QuotientRepresentation` as used in
`Langlands.GroupScheme.SchemeActionQuotientGeometry`. Its projection is
surjective. Freeness identifies the pullback along the projection with the
product with the acting group, so `classMap_property` gives étaleness by
descent. The representation's `existsUnique_act` and `invariant` give both
directions of the equivalence between equal images and existence of a
unique translating element on each test.

For the action of $D$, the surjective étale projection is locally of finite
type, so every $\bar k$-point of the quotient lifts to $X$. Finally the
monomorphism identifies $D(\bar k)$ with the image subgroup `L.points`.
Transporting the unique translating element along this equivalence gives
the claimed description of the geometric fibres.

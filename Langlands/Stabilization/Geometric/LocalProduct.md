# The local product structure of a global K-group

The source is James Arthur, *A stable trace formula I. General
expansions*, §4, pp. 51–53 (`arthur-stable-trace-formula-I`), including
the homomorphism convention of *On the transfer of distributions:
weighted orbital integrals*, §1, pp. 8–9
(`arthur-1999-transfer-distributions-weighted-orbital-integrals`).
`GlobalKGroup F` bundles the global component condition of `KFamily F`
with a local product structure for a number field \(F\).

## The local maps

`AtPlace F v` uses the infinite-place completion or the finite-place
adic completion with its own field structure. The map `AtPlace.equiv`
to the bundled local coefficient algebra `Global.placeCompletion F v`
is the identity in either case. `AtPlace.projection` takes the corresponding
coordinate of the actual adele ring. `Component.pointTopology` is the
topology defined by regular functions on a component over a topological
field.

`Localization` describes the map over a field extension \(K/F\), used
here for \(K=F_v\). It includes a map \(i\mapsto i_v\) on components and
isomorphisms
\[
G_i\times_F K \simeq G_{v,i_v}
\]
with compatible isomorphisms on the simply connected covers of the
derived groups. `ClosureMap` gives the embedding of the original
algebraic closure in the local one as a map of spectra over \(F\),
and restriction of automorphisms with the commuting square for this
embedding. `Localization.compatible` asks for a pair of frames such that
the local isomorphisms agree, via these identifications, with the
original ones on every geometric test and the local cochains agree
with the restricted cochains. `forget` and `forgetSC` perform the
comparisons by the pullback adjunction. No injectivity on component
indices is required at an individual place.

## Restricted product

The disjoint families are indexed globally by \(i\) and on the product
side by tuples \(j=(j_v)_v\). The index map \(i\mapsto(i_v)_v\) is
bijective. On a finite set \(V\) the projections are required to be
surjective, and injective if \(V\) contains every infinite place. These
component properties stated on p. 53 are included as explicit data.

For each tuple `RestrictedComponent` gives a group scheme \(R_j\)
over \(\mathbb A_F\) and its identifications with the local components
over \(F_v\). For \(j=(i_v)_v\), `ProductIdentification` specifies a
group scheme isomorphism
\[
G_i\times_F \mathbb A_F \simeq R_j .
\]
The isomorphism must specialize to each given localization via the
canonical pullback comparison `AtPlace.throughAdeles`. The restriction
on points is explicit. Choose compact open subgroups \(U_{v,j_v}\) of
the finite local components, depending only on the local index and
place. The map
\[
G_i(\mathbb A_F)\longrightarrow\prod_v G_{v,i_v}(F_v)
\]
is injective with image precisely the families belonging to
\(U_{v,i_v}\) at all but finitely many finite places. The map in this
condition is computed from the adele projections and the same local
scheme isomorphisms. Changing finitely many of the \(U_{v,j_v}\)
does not affect this membership criterion. There is no choice of
hyperspecial normalization or measure here.

`GlobalKGroup.Indices`, `ComponentPoints` and `Points` describe the
component tuples, their groups and the disjoint union \(G_V(F_V)\).
`rationalAt` applies the actual maps on rational points. `AdelicPoints`
retains the global index on \(G_i(\mathbb A_F)\). This presentation
specifies a local product as input. It does not prove existence of such
a structure on a given multiple group.

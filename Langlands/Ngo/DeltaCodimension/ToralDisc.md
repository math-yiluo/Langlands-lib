# Invariant coordinates on a framed formal disc

`Langlands.Ngo.DeltaCodimension.ToralDiscStatement` isolates the coordinate
change used when applying Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 5.7.2, pp. 103–104, to a quasi-split form. The statement is a
derived compatibility for the restriction of sections to discs.

Fix a formal disc `d` over a field `K` on the curve over `k`, a line frame
and an outer torsor section over that disc. A polynomial presentation `F`
of the split toral invariants over `K` is given. With finite Weyl group,
there is one `DiscTrivialization` of the twisted Chevalley bundle over
`K⟦t⟧`, indexed by the generators. It works simultaneously for every
extension `φ` from `K` to `Ω` and every section over the corresponding
geometric base `Spec Ω`. Neither extension field needs to be algebraically closed.

`discMap` is the map of discs over the original curve induced by the
coefficient map. `discPoint` evaluates the section on the extended disc.
In the chosen trivialization the series `localArc` are the values of the
scalar extensions of the generators under a single `Ω`-algebra map `a`
from the split invariant ring over `Ω` to `Ω⟦t⟧`. After composing with the
map on invariants from `k`, the point of the split base defined by `a`
agrees with `baseCoords` in the two restricted frames. Thus the map used
for evaluating generators also gives the point for pulling back the
split cameral cover.

The construction comes from the two frame isomorphisms, scalar extension
of the invariant algebra along field extensions, and base change of a
polynomial presentation to the power series ring. The assertion concerns
given frames and generators. Their existence and any regularity or defect
calculation for the arc are separate questions.

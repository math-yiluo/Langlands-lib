# Principal coordinates on an isomorphism-closed part of a Higgs fibre

Let \(X\) be a smooth separated integral curve with Noetherian underlying
space over an algebraically closed field. Work over this field with
disc coordinates at every point and a finite set of closed marks.
Take a smooth affine group scheme acting on \(V\), an affine invariant
map \(\chi\colon V\to C\), a parameter \(a\), and a reference Higgs
object above \(a\) with sections on the marked discs. Fix a commutative
group scheme \(J\) over \(C\), affine, flat and locally of finite
presentation, with stabilizer evaluation giving a gerbe presentation
on an open \(O\) of \(V\).

Use an open \(R\) of \(C\) with \(\chi^{-1}(R)\subseteq O\), containing
the image of the parameter off the marks. Assume `RegularTorusChart`
for \(J\) over \(R\), with character group finite free over \(\mathbb Z\).
The toral scheme over \(C\) is surjective over \(R\), and the splitting
scheme over the curve is surjective. Under these hypotheses
`geometricPunctureSections` supplies the local sections required by
`orbitPresentation`.

Let the cut be a property of objects in this Higgs fibre closed under
isomorphisms. `RetainedPairs` consists of a marked Springer tuple and
an away family of Picard classes such that gluing the tuple and twisting
by the chosen `realizeAway` torsor gives an object satisfying the cut.
The rational centralizer acts by `retainedAction` because every move of
`principalPairAction` induces an isomorphism by `principalPairIso`.
The two action laws descend to the subtype by extensionality.

`orbit_generate` applies to every Picard torsor. The generic point
lies in the complement of the marks by `generic_mem_away`, hence the
preimage of \(R\) is nonempty. The torus chart now gives a rational
frame by `picardGenericFrame`, and `orbit_generate_frame` expresses
the torsor in terms of a marked modification and an away representative.

`principalCoordinates` constructs `LoopPresentation.Coordinates` on
these retained pairs. The projections separate pairs and realize
exactly the stipulated cut by definition. The action on each projection
is the corresponding principal move. Generation follows as above, and
`orbitPrincipalEquiv` identifies the principal points over each marked
and away change with the set of global comparisons. Thus the construction
can be used with `LoopPresentation.Coordinates.homEquiv` for individual
arrow sets and with `LoopPresentation.Coordinates.coarse` when supplied
with coarse classes on the cut.

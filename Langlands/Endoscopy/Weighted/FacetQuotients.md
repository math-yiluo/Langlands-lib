# Comparing rational Lie quotients

Let two geometric charts realize the same transport \(t\) over fields
with the same finite residue field. For each position \(v\) satisfying
`t.Position v` and every rational depth \(d\), `Chart.Realizes.compare`
gives an additive equivalence
\[
  \mathfrak g_{v,d}/\mathfrak g_{v,d+}
  \;\simeq\;
  \mathfrak g'_{v,d}/\mathfrak g'_{v,d+}.
\]
This is the common finite Lie grade in the split coordinates of
Waldspurger E §§2.1–2.3 with matching normalizer data as in C §§1.1–1.5.
The two local fields may lie in different universes. No choices of
compact reductions enter the construction.

`Chart.Realizes.coordinates` obtains rational coordinates from
`coordinatesStatement`. Their uniqueness follows from `Denominator.vec_eq`
by checking equality of each coefficient in the separable closure.
`Chart.Realizes.common_grid` combines `weightImageStatement` and the
two instances of `denominatorStatement` to give a single positive
denominator prime to the residue characteristic.

In each chart, `fixedGrade` and `liftGradeStatement` give the two
inclusions identifying the image of the leading map with `t.grade v d`.
Its kernel inside the lattice is the strict lattice. Thus `gradeEquiv`
is the first isomorphism theorem, and `finiteGrade` gives finiteness of
the quotient. Composing the first equivalence with the inverse of the
second identifies precisely the classes of vectors with equal leading
terms. For three charts the middle equivalences cancel, giving
`compare_trans`.

For compatible restrictions of the coordinates and transport,
`compare_restrict_iff` applies `reduce_map` to each inclusion of Lie
lattices. Both comparisons use the same injective extension by zero on
root entries, so the two ambient classes correspond exactly when the
subgroup classes do. Given a `CommonFacets` model,
`CommonFacets.compareQuotient_eq` identifies its quotient comparison with
the map above by proof irrelevance.

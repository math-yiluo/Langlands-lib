# Scalar extension of the weights in ordinary torus charts

Let $E/F$ be a finite Galois extension of nonarchimedean local fields
with compatible valuations and continuous structure map. Use Levi data
with a torus alignment and an $F$-isomorphism of separable closures
realizing its comparison of geometric base points. Suppose two ordinary
charts have corresponding toral parameters, their base vectors agree
up to rational conjugacy after scalar extension, and their weights $w,w'$
evaluate by the same function on the abstract cocharacter lattice.

`TorusAlignment.scalar_evaluation_pow` proves that whenever the rational
representative for $d$ over $E$ is conjugate in the Levi to the scalar
extension of the representative for $c$ over $F$,

$$w'(d)=w(c)^{[E:F]}.$$

In particular `TorusAlignment.scalar_evaluation` gives $w(c)=w'(d)$ if
$[E:F]$ is congruent to one modulo the lower family's ordinary scalar
period. No class bijection is needed for this pointwise result.

## Proof

Use the ordinary chart conventions of `OrdinaryEvaluation`. In particular,
the dual torus elements used in the class evaluation are the inverses of
the fixed points supplied by the two charts. `OrdinaryChart.fieldEvaluation`
evaluates this inverse fixed point on the extension of a cocharacter of
the intermediate field. Its complex value is the prescribed function
of the cocharacter coordinates by `fieldEvaluation_eq`.
For a common finite Galois
splitting field, `TorusAlignment.chart_coordinates` gives equality of the
coordinates of corresponding cocharacters. Evaluating the common function
therefore identifies the two inverse fixed points on the finite lattices.

If $n$ matches the base vectors and $m$ matches the representatives, adjust
the group isomorphism by conjugation by $n$. This makes the base vectors
agree exactly, and the conjugator for the representatives becomes $mn^{-1}$.
The adjusted isomorphism restricts to an isomorphism of the centralizer
tori by `scalarCentralizer`. The identity `scalar_classInvariant` takes
one invariant to the other through the induced map on cocycles. Now
`ScalarTorusCup.value` gives the degree power on the values of the two
class maps. Passing from complex units to complex numbers gives
`TorusAlignment.scalar_evaluation_over`.

For the required common field take a finite Galois splitting field for
the lower centralizer inside the upper separable closure and form its
compositum with the image of $E$. This field is finite Galois over $F$,
is Galois over $E$, and splits both centralizers by the adjusted torus
isomorphism. Composing its inclusion with the inverse of the comparison
of separable closures supplies the lower embedding. Finally the power
is removed by `Evaluates.pow_eq_of_modEq` from `ScalarCharacterPeriod`.

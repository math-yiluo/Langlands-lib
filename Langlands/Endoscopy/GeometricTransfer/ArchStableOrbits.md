# Rational orbit covers for stable semisimple support

`stableClassInChart θ p` consists of the semisimple points satisfying
`MW.StableInChart θ p`, the criterion (st1) in Mœglin–Waldspurger, vol. 1,
I.4.4, pp. 81–82. The application is to the orbit support condition in
I.5.2, p. 121, and finite unions of stable classes as in I.5.7, p. 134.
The orbit constructions here are derived from the geometric orbit covers
in `ArchGeometricOrbits`.

`geometric_chart_iff` transports the conjugation equation on base change
through `baseChangeBasePointsEquiv`. In the right conjugation convention
$x^{-1}p\theta(x)=q$ becomes $p=xq\theta(x)^{-1}$ in the chart. Thus
`geometric_of_stable_chart` follows by forgetting the Galois condition.
A rational conjugator has trivial Galois difference, giving
`stable_chart_of_conj`. Over an algebraically closed field every absolute
Galois automorphism is the identity because every element of the algebraic
closure comes from the base. This proves `stable_chart_iff_of_isAlgClosed`
also for singular semisimple points.

For an `RCLike` field, `OrbitRepresentatives.restrict` works for any subset
of the given semisimple set. For each original representative whose rational
orbit meets the subset, choose a point of intersection. Composing the inverse
of its transporter with the transporter to the desired point proves coverage.
`OrbitRepresentatives.ofSemisimple` then gives the unipotent representatives
at the new points. Applied to a geometric class this gives
`stableChartRepresentatives` for one stable semisimple class.

`TraceClasses.stable_union` uses the finite set `C.orbits.reps` to express a
finite union of geometric semisimple classes as a finite union of (st1)
semisimple classes. Rational conjugacy gives coverage, and geometric trace
values show that all the pieces lie in the original union. This expression
allows repeated classes and the empty union.

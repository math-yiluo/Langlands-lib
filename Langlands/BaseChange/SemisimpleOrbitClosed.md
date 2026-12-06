# Closed conjugacy orbits

`isClosed_range_unitConj_of_separable` concerns the unit group of a Hausdorff
topological algebra over a field. If the units are open in the algebra and
a separable polynomial annihilates a unit, its conjugacy class is closed
in the unit group.

The proof uses an ordered divided difference. Write
\(S_P(x,b)=\sum_n P_n\sum_{i<n}x^i b^{n-1-i}\). Telescoping gives
\(xS_P(x,b)-S_P(x,b)b=P(x)-P(b)\) for arbitrary \(x,b\). If \(b\) lies
in the closure of the class, it satisfies \(P(b)=0\)
by continuity. At \(x=b\) the divided difference is \(P'(b)\), a unit by
the Bézout identity for \(P\) and \(P'\). Openness of the units then gives
a nearby point \(x\) of the class with \(S_P(x,b)\) invertible. The
telescoping identity makes this unit a conjugator from \(x\) to \(b\).

`isClosed_range_cyclicTwistedConj_of_closedNorm` proves closedness of a
twisted class in the general linear group over a cyclic algebra when the
ordinary conjugacy class of its ordered norm is closed. Norm equivariance
puts the twisted class in the preimage of that ordinary class. The
injectivity clause of `cyclicNormLemma` gives the reverse inclusion, and
the ordered norm is continuous.

The module also gives two supporting facts. Matrix units over a finite
algebra with its module topology are open, by applying the finite-algebra
result with the matrix topology written as a finite product. A map
expressed in product coordinates has closed range when it acts by maps
with closed range on each factor.

The ordered divided difference argument is an internal algebraic proof.
The norm argument uses the Library's cyclic-algebra version of the
norm injectivity in Arthur and Clozel, *Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula* (1989), Chapter 1,
Lemma 1.1(ii), printed pp. 3–4 (`arthur-clozel-1989-base-change`).

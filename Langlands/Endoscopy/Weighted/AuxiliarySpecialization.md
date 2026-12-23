# Reduction of toral lifts of integral invariant values

Let \(C\) be a Levi quotient chart with finite root index and finite free
character lattice for its Levi root datum \(P\). Let \(R\) be a commutative
\(k\)-algebra mapping to a field \(\Omega\) over \(k\), and let \(B\) be
its integral closure in \(\Omega\). Suppose \(b\) is an \(R\)-point of
the invariant quotient over \(k\), and \(X\) is a toral lift of its
image over \(\Omega\).

`LeviQuotientChart.lift_isIntegral` shows that evaluation at \(X\) takes
the entire toral algebra into \(B\). Indeed `Ngo.toralAlgebra_finite`
gives a finite module over the invariant subalgebra. The resulting monic
equations map to monic equations over \(R\) by the equality of invariant
values, using `IsIntegral.map_of_comp_eq`.

For a \(k\)-algebra map \(r:R\to\Delta\) to a field and a ring map
\(\varphi:B\to\Delta\) extending it, `LeviQuotientChart.specialize`
constructs \(Y\) with invariant value \(r\circ b\) and with every
coordinate \(Y(\chi)\) the image under \(\varphi\) of \(X(\chi)\)
viewed in \(B\). Restrict evaluation to \(B\), compose with \(\varphi\),
and use `vector` to read off the linear coordinates. `lift_vector`
recovers the composite on all functions, including the invariants.

The coordinate condition is `ToralPoint.Specializes X φ Y`. Its lemma
`regular` lifts ambient regularity, since a zero root value would still
be zero after applying \(\varphi\). Its lemma `twist` shows that if
\(\varphi\) intertwines a Galois element with a function on the residue
field, then the same Weyl element realizes the two actions on \(X\)
and \(Y\). This follows by applying the coordinate condition at \(\chi\)
and \(w^{-1}\chi\).

This provides the specialization step for the split place in HD §16.6.2
with an arbitrary choice of reduction on the integral closure.

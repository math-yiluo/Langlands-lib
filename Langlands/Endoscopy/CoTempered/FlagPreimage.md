# A single compact test for two standard integrals

In AGIKMS, Theorem 6.5.1, the maximal and refined integral formulas
use a common measure on the maximal radical \(N\). This module
calculates the compact test for matching those two normalizations
when the compact subgroup is compatible with the outer Levi projection.

Write \(U\) for the refined radical, \(L\) for the outer Levi and \(w\)
for the common reflection lift. `Reflection.intersection` proves
\[
 U\cap wUw^{-1}=L\cap U.
\]
The projection of an element of the left side lies in \(L\cap U\),
which is carried into \(wUw^{-1}\) by the positivity assumption.
Dividing by that projection leaves an element of \(N\cap wUw^{-1}\),
which is trivial by the opposite radical condition.

The compact test is the set of \(u\in N\) with \(w^{-1}uw\in K\).
It is open, contains the identity and is compact for compact \(K\)
by closedness of \(N\). Its Haar mass is finite and positive. For a
lift in \(K\) the set is simply \(N\cap K\).

In the maximal quotient every representative of the orbit over \(u\),
after conjugation, is \(u\) itself. In the refined quotient such a
representative \(y\) differs from \(u\) on the left by an element of
\(L\cap U\), necessarily its outer Levi projection. `CompactProjection`
requires the projection to preserve \(wKw^{-1}\) on \(U\). We can then
divide \(y\) by this projection and still have an element of \(wKw^{-1}\).
Conversely \(w^{-1}uw\) itself witnesses membership in either orbit.
For \(w\in K\) it suffices for the projection to preserve \(K\) on
the outer parabolic.

`FlagTorus.Frame.Rectangle.convergence` applies these two preimage
identities to the rational rectangle. It uses the lower orbit law,
the literal lower coefficient identification and the displayed fraction
of regular functions from the base edge. It requires matching subgroups
and lifts, the compact projection property, a base edge with this mass,
the maximal orbit law and value, compatible chamber coordinates and the
scalar formula at a point of convergence. The choice of the common
Haar measure, including its self-dual normalization, remains external.

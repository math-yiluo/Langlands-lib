# Computing the weighted rows on finitely many heights

`TwistedFiniteLinkStatement` gives a common cutoff for the ordinary
invariant expansion and the compact theta expansion. It specializes
Mœglin–Waldspurger, vol. 1, II.1.5, p. 196 (linear extension),
II.1.6, pp. 197–198 (the invariant recursion), and II.1.7(1),
p. 198 (height support), to the link in vol. 2, VIII.1.9(1), p. 954,
and VIII.1.9(3), p. 955.

Work over a nonarchimedean local field of characteristic zero.
Use stable coordinates on the bottom twisted Levi and the convergent
point family with its neutral centralizer measures, measure transport,
integrability and descent on the orbital quotient. Assume a unitary
source character and alignment of the perturbation data under rational
twisted conjugacy in every row. The generation input is the named
[measured spanning law](Weighted/MeasuredSpanningStatement.md).
The statement includes `PointMeasures.Presentation` as a conclusion.

For any compact system with the conjugation, density and height
conditions of `PointLaws` and any compatible `OrdinaryMaps`, there is
a unique invariant family \(I\). Suppose the geometric distribution
\(d\) is carried by \(\Omega\), a set contained in finitely many rational
orbits. Its stable parameter image is finite. Let \(s\) be **any**
finite set containing this image. For each intermediate Levi \(L\)
form the set
\[
 H_L(s)=\{p_{M,L}(h(y))\mid y\in s\},
\]
where \(h\) is the bottom height in stable coordinates and \(p_{M,L}\)
is the affine Levi projection. `StableCoordinates.restrictTo` sums the
compact components of an almost compact class indexed by \(H_L(s)\).
Coincident projections contribute once.

In every row \(I_L(d,q)\) equals its value on the compact class so
obtained, included back into the almost compact quotient. In particular,
the expansion of the modified weighted form `P.weighted` uses only
these compact restrictions of the ordinary maps. The expansion of
`P.compact` uses the same restrictions of compact theta. The set \(s\)
works for all tests and all rows, including when generators on boundary
orbits occur in the presentation of \(d\).

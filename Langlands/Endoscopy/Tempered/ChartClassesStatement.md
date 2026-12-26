# Comparing rational classes on a conjugacy chart

`ChartClassesStatement` gives a geometric criterion for
`ChartRows.Corresponds`, used when restricting transfer to small tests
in the regular coefficient comparison of AGIKMS, Appendix D.4,
pp. 188–189. It is a derived result. The group and Lie orbit sets,
their weights and the choice of Haar normalization must be checked in
each application.

Let \(F\) be a nonarchimedean local field, \(G\) a locally compact
second countable Hausdorff topological group with Borel Haar measure
\(\mu\), and \(Y\) a topological space with an \(F\)-vector space
structure and a \(G\)-action commuting with scalars. Let \(e\) be a
homeomorphism between open subsets of \(Y\) and \(G\) satisfying
`Generic.ConjugacyChart`. This means that whenever \(x,z\) are in its
source, \(g^{-1} e(x)g=e(z)\) holds exactly when \(g^{-1}\cdot x=z\).

Compare a measured row \(A\) with points \(x_i\) and weights \(a_i\)
to the row at \(\gamma\) of an identity-twist datum \(T\) with points
\(y_j\) and weights \(b_j=T.\mathrm{factor}(\gamma,y_j)\). Assume
`T.IsNormalized μ` for the datum. On the chosen group row the
centralizer measures give volume one to their largest compact open
subgroups. For each term of \(A\), `OrbitTerm.UnitVolume` requires
that its quotient measure be compatible with \(\mu\) and the
right-invariant Haar measure of this normalization on its stabilizer.
It includes existence of the largest compact open subgroup.

For \(t\in F^\times\) and \(d\) a natural number assume the following.

* Each list separates rational orbits. Every orbit of \(t^2 x_i\)
  meets the source of \(e\), and every conjugacy class of \(y_j\)
  meets its target.
* In the chart, \(x\) belongs to the union of the scaled orbits
  exactly when \(e(x)\) belongs to the union of the conjugacy classes.
* Whenever \(e(t^2(u^{-1}\cdot x_i))=v^{-1}y_jv\) with the argument
  in the source, \(b_j=\mathrm{dilationRadius}(t)^d a_i\).

Then there is a bijection of the full index sets with these weight
equalities. For each matched pair, some \(w,u\in G\) give a chart
point \(t^2(u^{-1}\cdot x_i)\) with image \(u^{-1}(w^{-1}y_jw)u\).
The stabilizer of \(x_i\) equals the centralizer of \(w^{-1}y_jw\).
The quotient measure of the Lie term agrees with the image of the
group quotient measure under \([g]\mapsto[w^{-1}g]\), including the
identification of the quotient measurable spaces. This criterion
allows both lists to be empty.

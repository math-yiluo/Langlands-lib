# Ordered matching near the identity and along square dilations

`Langlands.Endoscopy.Tempered.PacketNeighborhoodsStatement` gives a
criterion for the neighborhood and ray conditions in `TablePlace.TensorRows`.
It is a derived step for the use of local character expansions and homogeneity
in AGIKMS, Appendix D.3 and D.4 (arXiv 2410.13504v3, pp. 183–184 and 188–189).

Fix the source identity subgroup of a table place and coordinates on its
positive and negative endoscopic factors. Assume the supported matching and
component hypotheses of `PacketChartStatement`, with normalized group
orbital measures for the three ordinary data. The source measure is the
restriction of the given Haar measure. The two factor measures are two-sided
Haar measures, and their product is used on the ordered pair.

Consider three families of Lie orbital rows \(X_q,A_q,B_q\), with exponents
\(d,r_1,r_2\), indexed by the same \(q\). The actions commute with scalars
over the nonarchimedean local field \(F\), and the product action is
componentwise. Each chart must identify conjugators between points in its
domain. Both target charts contain the identity in their images.

* `OrbitRow.Rescales` requires a bijection of the terms of two rows.
  At \(t\in F^\times\), the new points are \(t^2\) times the old points,
  the stabilizers and quotient measures agree, and the weights are
  multiplied by \(\lvert t\rvert^d\) for the row's exponent \(d\).
  For every \(q,t\) there must be **one** index \(q'\) giving this
  rescaling in all three rows.
* Assume a common invariant of the source and ordered target, continuous
  at their identities with the same value there. On the orbits for the
  regular group index \(\gamma\) both invariants have value \(\xi(\gamma)\).
  For \(\xi(\gamma)\) in a fixed neighborhood of the identity value one
  index \(q\) must give `ChartRows.Fiber` for all three undilated rows.
* In `Fiber` the Lie representatives cover a set \(V\) by distinct rational
  orbits. All their conjugates belong to \(V\), with weights given by a
  function on \(V\). Inside the chart, membership in \(V\) is equivalent
  to mapping to a listed group class, with the same weight. The group
  classes are distinct. Every class on each side meets the chart.
  Centralizer measures use volume one on the largest compact open
  subgroup, as specified by `OrbitTerm.UnitVolume` and the group datum.

The conclusion supplies a product row \(M_q\) realizing `TensorRow` for
each pair \(A_q,B_q\), and `OrbitalNeighborhoods` for \(X,M\) with exponents
\(d,r_1+r_2\) and the given packet matching in product coordinates. Thus
on fixed identity neighborhoods the chart equations imply matching for
every dilation parameter. Also, for every \(q_0,s,m\) there is one \(q\)
such that each row at \(q_0\), evaluated along its normalized ray at
\(s^m\), equals the corresponding distribution at \(q\). The criterion
leaves the identification of the regular fibers, weights, measures and
their scaling for the particular endoscopic groups to the application.

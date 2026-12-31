# Infinitesimal specialization in the connected comparison

`HeckeRestrictionStatement` gives the [connected comparison](HeckeOrdinaryTotal.md)
with a criterion for deriving the size condition on the ordinary spectral
sites. The radius is the length of the imaginary part as in Arthur,
*The endoscopic classification of representations*, §3.1, p. 123.
The comparison uses (3.2.3), the quasisplit difference and extension by
zero on the other components in §3.2, pp. 134–135. The subtraction on
adelic tests is that of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, II, X.5.8, pp. 1216–1217. The choice of destinations
below is an internal construction for the transfer rows.

## Descent and the choice of destination

On a proper link, write \(Z'\) and \(Z\) for the source and target
enveloping centers of the spectral transfer. The
[infinitesimal restriction](../Spectral/AdelicLabelTransfer.md)
consists of the specialization \(p:Z'\twoheadrightarrow Q\) at the
auxiliary central character and the pullback \(q:Z\to Q\). The source
here is the lower quasisplit group. `Central` asks that
\[
 \ker p\subseteq\ker\xi
\]
for the infinitesimal character \(\xi\) of every index with nonzero
stable coefficient. This tests the kernel on the actual stable
subtraction at the lower site.

`factor` descends the ring homomorphism along the surjection and
checks its action on complex scalars by lifting them. Thus
\(\xi=\chi\circ p\) for a complex algebra character \(\chi\) of \(Q\).
Conversely every such character kills the kernel after composition
with \(p\). By uniqueness of descent, `specializes_iff` identifies the
kernel condition with existence of a unique related target
\(\nu=\chi\circ q\).

`rows` chooses this target whenever it exists and keeps the old
destination otherwise. The support bounds in `DiscreteSource.Inputs`
already force the old destination to be related at every nonzero row
entry on an allowed level. There `fixed` proves the two choices equal.
This supplies the label condition for `inputs`. All other bounds,
coherence and trace comparisons carry over unchanged. In particular
there is no change to the coefficients attached to a level and pair
of source labels.

For each link `Conditions.metric` requires a
[restriction metric](../Ordinary/Spectral/RadiusMetric.md). The
imaginary representatives of related characters have common
coefficients in two lists of vectors with equal Gram matrices.
Applying the resulting equality of lengths to the chosen destination
gives `size` for all source characters occurring in the stable
coefficients, including characters whose traces vanish on matching
tests.

## The ordinary sites

Start with [ordinary site data](HeckeOrdinarySites.md).
`Conditions.spectral` retains the spectral inputs, including stable
semi-finiteness, transfer comparisons and support bounds.
`Conditions.test` retains the orbital product coordinates on each
link. The specialization and metric conditions above supply the other
two fields. `sites` makes the choice on every link. The subtracted
coefficients use only row totals, the transferred distribution uses
the same tests and lower coefficients, and `atPair` uses the central
relation itself. This gives the three equalities in `unchanged` by
definition. `Conditions.hypotheses` builds the ordinary site hypotheses
for this choice, including `PreservesSize`.

Given `D.Inputs`, the comparison `AtLink` therefore applies on the
original sites. Globally matching adelic tests project to matching
Hecke tests. Each transferred term at \(t\geq0\) agrees with the
corresponding lower stable trace at \(t\), and the sum over \(t\)
is the transferred stable value.

Finally `D.Covers R` supplies the ordinary stabilization hypotheses on
cofinal levels, including realization of matches and the auxiliary,
stable and difference comparisons. The last conclusion also requires
compatible height readings and relevance of the principal datum at
a quasisplit ambient site. With these inputs from ordinary stabilization,
the trace formula and endoscopy, `HeckeOrdinaryTotal.Conclusion` gives
the formula at each radius for the projected test extended by zero,
the joint sum and both iterated sums over elliptic classes and radii.
It identifies the self term, the evaluations on compatible lifts and
the sums for valid auxiliary refinements. These assertions use the
site charts given by `Conditions.hypotheses`.

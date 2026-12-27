# The generic constituent of the selected connected induction

In AGIKMS, Appendix D.2, pp. 181–182, the source of the intertwining
relation uses the fixed inducing classes. The scalar on the generic
constituent is required to be one. For classical groups the authors cite
both Theorem 1.8.1(1), p. 27, on the induced Jacquet functionals, and
Lemma 6.3.1, pp. 106–107, on the paired map on the inducing space.
Remark D.2.2 uses the connected normalizer and connected tests for an
even orthogonal group. `ArthurSelectionStatement` is a conditional
source calculation in this setting.

Fix a table place \(P\), signed inducing data \(S\) and a connected
source \(Y\). The data `Y.Geometry` include the hypotheses of Whittaker
heredity on the connected group, multiplicity one for generic inducing
members, a unique generic Levi member with trivial label, its fixedness,
and `FiniteLocal.Selection`. This last hypothesis relates the selected
representations **and paired operators** to actual blocks of the
restricted inductions, allowing conjugation. The operator on each fixed
class is the composite `Y.T` built from `Y.intertwine` and `Y.pairing`.

Use the given packet realizations and `ArthurOperatorData` with
`SignedSource.Charts` at translation \(1\). These hypotheses include
the regular section and pinned comparisons. There are two alternatives.

* On the full group use one cell per relevant class, full heredity and
  smoothness, and the bound `ConnectedLines` on the residual restrictions.
  Two independent inducing forms can occur on a full orthogonal module.
* At the trivial split endpoint of residual degree zero use `OrdinaryCells`
  and the charts relative to the identity component. This includes the
  geometry with two translates of the connected cell.

The conclusion supplies `Ordinary` or `CommonCell`, the connected
`Conditions` including the full Whittaker equation, invariance of every
selected Whittaker functional, and admissibility. When the specified
automorphism \(c\) is involutive, the source identity for **every**
connected test \(f\) is
\[
  P.R.\mathrm{value}(P.p,P.z,\operatorname{extend} f)
    =Y.\mathrm{op}\bigl((f+f\circ c^{-1})/2\bigr).
\]
The left side includes division by the component index. The selected
trace on the right is nonzero on some averaged test.

For every given finite admissible irreducible splitting, there is
exactly one generic occurrence. It lies over the generic Levi member
with trivial label. `FixesGeneric` gives the identity on the included
copy. The diagonal coefficients expand the connected operator trace,
and the generic coefficient and the sum over generic occurrences are
both one. A nonzero connected test isolates the generic occurrence
among all the characters and gives operator trace one. This test need
not be invariant under \(c\).

The statement leaves the realization of the signed data, the geometry,
the analytic inputs and the existence of the splitting as separate
issues. It treats the source, without asserting the transfer identity
on the endoscopic target.

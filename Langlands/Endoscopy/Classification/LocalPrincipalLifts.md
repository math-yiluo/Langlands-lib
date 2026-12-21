# From orbital matching of central translates to the trace identities

`PacketTable.GLComparison.DeepLiftsStatement` states a conditional step in
the principal Jacquet comparison. Its source is the central translation
argument of B. Xu, *On the cuspidal support of discrete series for p-adic
quasisplit Sp(N) and SO(N)*, arXiv:1504.08364, Appendix C (TeX lines
2711–2769), used here in the setting of Xu, *On Mœglin's parametrization of
Arthur packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, (A.2).
The geometric hypothesis on specific tests is a derived formulation using
`Jacquet.DeepLevel.lift`. Xu uses character values.

For an ordinary Levi, `Ordinary.Level` specifies a central element and a
compact open level for the inclusion into the connected subgroup. The
weight in the lifted test is `HaarModulus.closedInverseHalfCharacter` on
the Levi, the one in `Aubert.General.normalizedJacquetFunctor`. The
ambient Haar measure is the restriction by comap to the connected subgroup.
For a twisted cut, `CutLevi.Level` uses the actual block embedding after
the chosen Levi isomorphism. The weight is the inverse of
`leviHalfModulus`. The ambient measure is the twisted test measure mapped
to the matrix group by `Y.target.symm`. The lift returns to the test
coordinates by pullback along the same map. Each level uses the Haar
measure selected for its Levi.

`A.DeepMatching` starts with one stable cut and any Levi tests matching
on all the specified Levi rows for each relevant Weyl label. It requires a
level \(C\) for the twisted test, a level \(C_b\) for each relevant
ordinary test, and nonzero scalars \(\chi_b\). For all sufficiently large
natural numbers \(n\), simultaneously on every ambient row in `A.rows`,
the required pair of matching tests is
\[
  C.\mathrm{lift}(n),\qquad
  \sum_{b\in\mathrm{weyl}(G,s)} \chi_b^n C_b.\mathrm{lift}(n).
\]
Here the sum is on the connected group. An empty Weyl set gives the zero
test. Different labels can use different levels even if they project to
the same ordinary parabolic.

The conclusion from `A.Presents` and `A.DeepMatching` is `A.DeepLifts`
of `LocalPrincipalJacquet`, including both eventual trace identities.
The geometric condition uses only the selected rows, levels and Haar
measures. It does not posit a character identity. The statement does
not assert the existence of these matching levels for a packet system.

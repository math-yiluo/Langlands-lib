# Induction traces at a principal comparison

`PacketTable.GLComparison.PrincipalTraceStatement` states the two character
formulas for `GLComparison.PrincipalData` needed on the induction side of
B. Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, pp. 946–948, in the derivation of (A.1).
The joint statement with explicit coordinates is internal. It separates the
character calculation from the descent of transfer factors and the matching
of orbital integrals.

For a comparison $Y$ and principal data $A$, `A.TraceCharts` specifies the
following conditions on the charts of `LocalPrincipalTerms`.

* The connected classical group, the ambient twisted group and each stable
  cut Levi are second countable. The ambient twist squares to the identity.
* For every standard label the ordinary radical has trivial inner modulus,
  and the root in the chart is the half character on the Levi obtained from
  conjugation on this radical.
* At every stable cut the chart root is the GL Levi half modulus under the
  chosen identification with the block Levi.

`PrincipalData` already supplies the Iwasawa measure identities, the
normalization of the test integrals and the admissibility of the required
representations. For these data `PrincipalTraceStatement` asserts both
`A.OrdinaryTrace` and `A.CutTrace`.

On the connected classical group, evaluate the trace of smooth normalized
induction of the normalized Jacquet module of the full restricted model at
an arbitrary test. This trace equals the Jacquet character on the chart's
constant term. The formula applies even if the restriction is reducible.
On GL, at a stable cut $s$, the unsigned summand `Y.cutTerm s f` equals the
twisted distribution of the normalized Jacquet module with the diagonal
coefficient operator on the chart's constant term of $f$. The former uses
the ambient Haar measure pulled back by `Y.target` and the latter uses the
chosen Haar measure on the cut Levi. There is no alternating sign in either
trace formula.

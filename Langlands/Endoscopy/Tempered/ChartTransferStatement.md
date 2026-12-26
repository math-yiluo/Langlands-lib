# Ordinary transfer near the identity

`ChartTransferStatement` gives a sufficient condition for `Generic.FactorNeighborhoods`
for a fixed system of Lie orbital sums. It addresses the passage from group
matching to local coordinates used with the character expansions in AGIKMS,
Appendix D.3 and D.4 (arXiv 2410.13504v3). It is a derived criterion.

Let \(G,H,K\) be topological groups with Borel measurable structures and
measures \(\mu,\nu,\rho\), with \(H,K\) Hausdorff. Fix three
`TwistedTransferDatum` with identity twist and a common index \(\gamma\in I\).
Each specifies finitely many representatives, weights and quotient measures
at each index. Write \(T_\gamma,L_\gamma,R_\gamma\) for their respective
`ordinarySum` evaluations. `ChartRows.Converges` requires integrability of
each representative's orbit function for every Schwartz–Bruhat test.
This is required on \(H,K\) to form the distributions `ChartRows.distribution`.
The group equation at \(\gamma\) is

\[
 T_\gamma(f)=(L_\gamma\otimes R_\gamma)(h).
\]

The source uses the integral expression directly. No normalization of the
three group data beyond the hypotheses below is imposed. To use this equation
for a particular transfer one must identify its weighted orbital sums.

Let \(F\) be a nonarchimedean local field. Take three topological spaces
with \(F\)-vector space structures and actions of the respective groups
commuting with scalars. Fix partial homeomorphisms \(e,a,b\) from these
spaces to the corresponding groups. Each satisfies `Generic.ConjugacyChart`,
so between any two points in its source the group conjugacy and Lie
transporter equations are equivalent. Fix three families of `OrbitRow`
indexed by the same \(q\in Q\), with degrees \(d,r,s\).

Let \(C\) be a topological space, \(c:I\to C\), \(v:G\to C\) and
\(v':H\times K\to C\). The last two maps are continuous at the identities
and agree there. On the conjugates of each source representative \(v\)
has value \(c(\gamma)\). On pairs of conjugates of target representatives
\(v'\) has this same value. For some neighborhood \(U\) of the common
identity value assume that whenever \(c(\gamma)\in U\), for every
\(t\in F^\times\) there exists a single \(q\) giving `ChartRows.Corresponds`
for all three families.

In the source this condition pairs the terms of row \(q\) bijectively with
the representatives at \(\gamma\). For each term at \(x\) of weight \(D\)
paired with a representative \(y\), the group weight is \(|t|^d D\) using
`dilationRadius`. There are \(w,u\in G\) such that, for \(z=w^{-1}yw\),

* the Lie quotient measure, including its stabilizer and measurable space,
  equals `ChartRows.transported` at \(y,w\), the quotient measure at \(y\)
  pushed to the quotient for \(z\) by conjugation transport,
* \(t^2(u^{-1}\cdot x)\) is in the chart and
  \(e(t^2(u^{-1}\cdot x))=u^{-1}zu\).

The same conditions hold for the other two rows with their own degrees,
measures and charts. They do not require all conjugates to lie in a chart.

Then there are fixed identity neighborhoods in the three groups on which
the equations tested by `FactorNeighborhoods` suffice for group matching.
Precisely, at any scale \(t\), take a source test \(f\) and finitely many
target factor tests \(u_i,v_i\) supported in the respective neighborhoods.
Suppose that for each row index and each triple of class families satisfying
`InChartAt` at that scale, the source `groupValue` on \(f\) is the sum
of the products of target `groupValue` evaluations on \(u_i,v_i\).
Then the displayed group equation holds for every \(\gamma\) with
\(h=\sum_i u_i\otimes v_i\).

# Matching a tensor lift from Lie orbital sums

`TwistedChartTransferStatement` gives a sufficient condition for the twisted matching hypothesis of `PrincipalDescentStatement` when the twisted chart uses `tensorLift` and `regularDilation`. It applies the raw tensor identity of `TwistedOrbitalDescentStatement` with the comparison of transfer factors separated out. This is a derived test-function formulation motivated by Varma, *On descent and the generic packet conjecture*, Proposition 4.8 and (4.3), p. 128, and Proposition 6.8 with its proof, pp. 146–147.

Let \(e\) be a local chart from a finite dimensional vector space \(X\) over a nonarchimedean local field to the fixed group \(H\), with zero in the chart source. Assume `TwistedFibers` for the tensor push, the Haar hypotheses of `TwistedOrbitalDescentStatement`, continuity of the twist and of \(\iota:H\to G\), and first test \(u\) of mass one. Fix a normalized `TwistedTransferDatum` \(T\). The groups here are locally compact Hausdorff, with Borel measure spaces.

* A `ChartOrbit` supplies \(m\in H\), \(\xi\in X\) and a closed embedding of \(Z_H(m)\backslash H\) into \(X\) sending the class of \(j\) to \(j^{-1}\cdot\xi\). This point lies in the source exactly when \(j^{-1}mj\) lies in the target, and the chart takes one to the other there. `eval` integrates the Lie test on this orbit using the specified ordinary centralizer quotient measure.
* `ChartOrbit.Compatible` assigns to each rational representative either `none`, for a class missing \(\iota(V)\), or a chart orbit with \(m\in V\) and representative \(\iota(m)\). In the latter case \(\iota\) identifies centralizers by a measure-preserving topological group isomorphism. The factor multiplying the **raw** twisted integral is assumed to be \(c\sqrt{\delta}\sqrt{\tau}\,\kappa_{ir}\). The weights \(\kappa_{ir}\) incorporate the normalizations on the Lie side. This hypothesis leaves the transfer-factor and discriminant calculations explicit.

Write \(R_n=\mathrm{regularDilation}(k,t_n,\varphi)\) with \(t_n\to0\), and let \(O_{ir}\) denote `eval` or zero in the `none` case. For an intermediate test \(w\), assume that at all sufficiently large scales, simultaneously for all stable classes \(i\),
\[
 U_{n,i}(w)=\sum_r\kappa_{ir}O_{ir}(R_n).
\]
If \(\delta>0\), the conclusion at all sufficiently large scales is `T.Matches` for the tensor lift of \(R_n\) and \(w\) with intermediate forms \(c(\sqrt{\tau}/\sqrt{\delta})U_{n,i}\). For \(\delta=D(\theta)\), \(\tau=D_T(\theta)\), this is the scalar in Proposition 6.8. The result does not construct matching Lie tests or identify the transfer datum for a particular group.

# Ordinary matching from local comparisons of measured fibers

`Langlands.Endoscopy.Tempered.NearTransferStatement` gives a local criterion for the ordinary matching equations used with character expansions in AGIKMS, Appendix D.4, pp. 188–189. It combines the [orbit condition near the identity](OrderedCutoffStatement.md) with the [comparison of measured fibers](PacketNeighborhoodsStatement.md).

Let \(G,H,K\) be second countable locally compact Hausdorff groups with Borel Haar measures. Take normalized identity-twist data \(T,L,R\) on these groups with common labels \(\gamma\), and assume convergence of the two target families on Schwartz–Bruhat tests. Over a nonarchimedean local field \(F\), use three modules with group actions commuting with scalars, conjugacy charts \(e,a,b\) and families of measured orbital rows \(X_q,A_q,B_q\).

Assume every \(t\in F^\times\) gives a common change of index by square dilation, preserving quotient measures and changing weights with exponents \(d,r,s\) respectively. Also assume that there are identity neighborhoods in \(G\) and \(H\times K\) with the following property. Whenever a source orbit or a pair of target orbits meets the corresponding neighborhood, one index \(q\) gives the three undilated `Fiber` comparisons for that label.

Then there are identity neighborhoods in the three groups giving `FactorNeighborhoods`. More precisely, let \(f\) and the factors of \(\sum_i u_i\otimes z_i\) be supported there. For any one \(t\in F^\times\), suppose the source group value equals the sum of the products of the two target group values for every index and all three choices of classes lying in the charts at \(t\). Then for every \(\gamma\),
\[
  \operatorname{ordinarySum}(T,\gamma,f)
  = \bigl(\operatorname{distribution}(L,\gamma)\otimes
         \operatorname{distribution}(R,\gamma)\bigr)
    \left(\sum_i u_i\otimes z_i\right).
\]
The neighborhoods work simultaneously for all parameters, labels and lengths of the tensor sum.

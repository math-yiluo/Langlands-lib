# Real analyticity on left compact-finite tests

`InducedAnalyticStatement` combines the twisted induction of Waldspurger,
*La formule des traces locale tordue*, §2.5 (3), with the weight in §2.7,
pp. 39–40. It is a derived step toward varying the weighted character in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
volume 1, V.1.2, pp. 468–471.

Fix a parabolic pair of a real reductive group, with maximal compact subgroup
\(K\) of the group. Induce a unitary admissible Hilbert representation
of the zero Levi whose Harish-Chandra module has finite length. Work on the
compact picture \(H\) at zero. For a root set \(\Phi\) and Levi space \(a\),
let the complex induction exponent \(\nu(x)\) depend real analytically on
\(x\in a^*\). Assume `CompatibleInductionTwist` at every such exponent for
a fixed base point \(\delta\) of a topological twisted space, unitary
character \(\chi\) and unitary coefficient map \(V\).

There are twisted actions with the same isometry \(T\) at \(\delta\).
On compact covariant sections it sends the vector of \(h\) to that of
\(h'\) with extensions at \(\nu(x)\) satisfying
\(h'(\operatorname{Ad}(\delta)g)=\chi(g)^{-1}Vh(g)\).
Write \(U_x(f)=\pi_{\nu(x)}(f)T\) for the integrated action in the chart
\(g\mapsto g\delta\), using a left Haar measure. Take smooth compactly
supported tests with finite-dimensional left \(K\)-translation span.
The compact-finite vectors at zero are semisimple with finite-dimensional
isotypic spaces \(H_i\) and bounded extensions \(\ell_i:H\to H_i\) of
the projections. For each such test there is a finite set \(I_f\) with
\(\ell_i U_x(f)=0\) for all \(x\) and \(i\notin I_f\).

Choose roots in \(\Phi\) restricting nontrivially to \(a\), opposite pairs
of scalar factors for them, and unitary identifications on each block as in
`ContinuedWeightStatement`. Assume `RankOneTransitions` and real analyticity
on every vector for each chamber. Let \(M_i(x)\) be `continuedWeight` for
these data, including at singular parameters. There is a closed weight
\(W_x\) defined on all compact-finite vectors, with full graph given by
\(W_x y=z\) exactly when \(\ell_i z=M_i(x)\ell_i y\) for every \(i\).
Then \(W_x U_x(f)\) is everywhere defined and trace class. Its trace

\[
  \sum_{i\in I_f}\operatorname{tr}_{H_i}
       \big(M_i(x)\,\ell_i U_x(f)|_{H_i}\big)
\]

is real analytic on \(a^*\). The common finite range of `InductionFiniteStatement`
gives the uniform support, so analyticity only involves finite sums. This
supplies spectral continuity on these tests. The hypotheses leave open the
identification of the block data with normalized intertwiners for a given
group and the estimates across types needed for general smooth tests.

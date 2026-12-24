# The ordinary diagonal defect on a rational support set

Arthur, *A stable trace formula III*, §3, pp. 30–31, passes from (3.3) to
(3.4) and represents the resulting germ by a test on the Levi. On p. 33
he uses independence to recover singular values. The nonarchimedean
statement `InvariantDefectGermExpansionStatement` treats these steps
together, retaining the contribution at the ambient group explicitly.

Use the paired developments and the two local induction hypotheses of
`IntermediateGermCancellation`. Assume an invariant clopen cut isolates
the Jordan fibres over \(O\) inside the given stable semisimple fibre.
Write \(B=\mathrm{sourceOver}(M,O)\), \(u\) for the ordinary Shalika
projection, \(e_i\) for normalized orbital evaluation and
\(E=I_M^{\mathcal E}-I_M\) for the weighted defect. Approach the centre
through ambient regular indices in the cut. For a fixed ambient quotient
test \(f\) put
\[
 d_i(f)=E(e_i)(f)-(g^{\mathcal E}-g)(e_i)(f).
\]

The space \(B\) is finite dimensional. For any finite basis \(b\) of
\(B\), eventually
\[
 d_i(f)=\sum_j [u(e_i)]_{b,j}\,E(b_j)(f).
\]
There is a linear map from ambient quotient tests to actual Levi tests
\(\varepsilon\) representing this germ. A Levi quotient test \(q\)
represents it precisely when
\(\delta(q)=E(\delta)(f)\) for all \(\delta\in B\), a condition in
particular satisfied by the class of \(\varepsilon(f)\).

If the two ambient germs agree on \(f\) near the centre on these rows,
the formula gives (3.4) itself. In that case eventual vanishing of the
regular defect at \(f\) is equivalent to vanishing on **all** of \(B\)
at \(f\). The neighbourhood can depend on the test. The paired
developments, the cut and the ambient comparison in this last implication
are hypotheses. No global comparison is used.

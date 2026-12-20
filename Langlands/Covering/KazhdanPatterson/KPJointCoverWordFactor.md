# Transport of compact convolution factors through outside words

For a representation \(\pi\) of a topological group \(M\), `HasTestAction μ π S`
means that \(S\) acts by integration against a continuous compactly supported
scalar function \(f\) with respect to \(\mu\). Suppose the action is isometric
with continuous orbits, and \(\mu\) is a sigma-finite Haar measure.

`HasTestAction.insert` treats a left multiplier acting by integration of
\(b(a)\pi(j(a))\), with continuous \(j\) and continuous compactly supported
\(b\) on the parameter space. It uses `kpTraceInsert.test` to obtain the test
\[
 g(y)=\int b(a)f(j(a)^{-1}y)\,d\nu(a).
\]
`kpTraceInsert.integral` identifies its action with the product. Induction in
`HasTestAction.word` iterates this construction, preserving the list order.

`KPTraceCoverData.jointTameOperator_test` takes \(M\) to be the covering group
modulo the split centre. The coordinate identity for the twisted embeddings
proves their continuity. Their compositions with the quotient map supply the
maps \(j\). The tests are the tame corner letters of `kpTraceWordTest`, including
the involutions specified by the word. The result applies to any initial
compact convolution factor. In particular, if \(B=ST^*\), the left factor of
\(W_l B=(W_l S)T^*\) remains a compact convolution whenever \(S\) is one.

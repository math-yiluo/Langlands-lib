# Smooth pairings with fixed-support tests

Let \(P\) and \(A\) be finite-dimensional real normed spaces, and let \(K\)
be a compact subset of \(A\). Let \(H \colon P \times A \to \mathbb C\) be
jointly smooth with \(H(p,x)=0\) for \(x\notin K\). The slice
`fixedSupportTestSlice` at \(p\) belongs to the space of smooth tests
supported in \(K\).

For any continuous real linear functional \(T\) on this test space with
values in \(\mathbb C\), `contDiff_fixedSupportTestPairing` proves that
\(p \mapsto T(H(p,\cdot))\) is smooth. Its Fréchet derivative in the
direction \(v\) is \(T\) applied to the test \(x \mapsto DH(p,x)(v,0)\).
The parameter derivative vanishes outside \(K\) because the entire
parameter slice at each such \(x\) is zero.

The proof applies `hasDerivAt_fixedSupportTestFamily` on each parameter
line. The resulting derivatives form a continuous family of linear maps
because their evaluations on each direction are continuous and \(P\)
is finite-dimensional. The mean-value inequality on the segment from
\(p\) to \(q\) bounds the linear approximation error by
\(\varepsilon\lVert q-p\rVert\) when the derivative varies by at most
\(\varepsilon\) there. This yields the Fréchet derivative. Induction on
the order of smoothness applies the same argument to the jointly smooth
directional derivatives of \(H\).

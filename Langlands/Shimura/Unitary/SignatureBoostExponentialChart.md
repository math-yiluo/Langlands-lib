# A boost chart with compact exponentials

For rank \(n\) and signature parameter \(r\), set \(p=\min(n,r)\) and
\(q=n-p\). The block \(B\) is an arbitrary complex \(p\times q\) matrix,
and \(A\) and \(D\) are skew-Hermitian complex matrices of sizes
\(p\times p\) and \(q\times q\), respectively.

The chart sends \((B,A,D)\) to the rectangular boost \(P(B)\) multiplied
by the block diagonal matrix with entries \(\exp A\) and \(\exp D\).
Reindexing the matrix to the standard signature convention gives an
element of `signatureUnitary n r`. The underlying matrix depends
\(C^1\)-smoothly on the three blocks over \(\mathbb R\).

The boost and both exponentials have identity value at the origin.
The real Fréchet product rule therefore adds their derivatives. The boost
contributes \(B\) and \(B^*\) in the cross blocks, and the two
exponentials contribute \(A\) and \(D\) in the diagonal blocks. After
reindexing, this is precisely `signatureBoostLieCoordinates` followed
by inclusion in the matrix algebra.

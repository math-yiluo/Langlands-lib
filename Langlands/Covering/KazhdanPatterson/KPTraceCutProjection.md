# Central projection of a cut operator

For a central test $s$ and a strongly continuous unitary action $\pi$,
`KPTraceCentralTest.centralSpace` is the joint eigenspace where each central
$z$ acts by $s.\omega(z)$. It is closed as an intersection of equalizers.
Write $P$ for its orthogonal projection, $A$ for integration of $s.f$, and
$T$ for an operator satisfying `RealizesCut`. Then `RealizesCut.eq_projection` gives

$$T=\left(\int s.w(z)\,d s.\mu(z)\right)P A.$$

This is a consequence of `KPTraceCentralTest.cut_pairing`. Pair $Tx$ with
an eigenvector $y$ in the first inner product slot. For $y\ne0$, preservation
of its squared norm implies $|s.\omega(z)|=1$. Acting on both slots by
$\pi(z)$ now cancels the character in the translated coefficient. For
$y=0$ the cancellation identity holds trivially. Integrating gives the pairing
with the displayed scalar times $Ax$. Since the range of $T$ lies in the
central eigenspace, the characterization of orthogonal projection gives the
formula. `RealizesCut.traceClass` follows by the trace ideal laws for
postcomposition and scalar multiplication from `TraceClassIdealProof`.

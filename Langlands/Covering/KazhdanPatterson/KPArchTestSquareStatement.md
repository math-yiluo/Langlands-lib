# An anti-genuine square test at infinity

Let $G$ be a second-countable locally compact Hausdorff Lie group modelled on a finite-dimensional real normed space, with left Haar measure $\mu$ on its Borel sets. Take a finite group $A$, a homomorphism $j:A\to G$ and a character $\varepsilon:A\to\mathbb C^\times$. Given $s\in C_c^\infty(G)$ form the smooth compactly supported correlation and its finite character projection
$$
 C_s(x)=\int_G\overline{s(y)}s(yx)\,d\mu(y),\qquad
 k(x)=\frac{1}{|A|}\sum_{a\in A}\varepsilon(a)C_s(j(a)x).
$$
`kpManifoldCorrelation` uses Gårding convolution for the inverse measure. `kpArchTestSquare` averages its translates. `KPArchTestSquareStatement` asserts the displayed pointwise formula for $k$ and the covariance $k(j(a)x)=\varepsilon(a)^{-1} k(x)$.

For every jointly continuous unitary action $\pi$ on a complex Hilbert space satisfying $\pi(j(a))=\varepsilon(a)I$, integration gives $\pi(k)=\pi(s)^*\pi(s)$. No irreducibility or trace class assumption is needed. The test depends only on the group data, measure and input test.

The construction adapts the left Haar correlation in `ArchimedeanCharacterKernels` to the smooth tests of `integratedManifoldTestAction` and adds the coefficient projection used for covering groups. It expresses the square in the labelled trace problem as the action of a single function, suitable for orbital integrals.

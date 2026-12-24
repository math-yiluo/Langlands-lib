# Continuity and domination for the outer Jacquet integral

These are analytic lemmas for the Archimedean induction in stages used in the comparison of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. They separate the estimates needed by `ArchimedeanJacquetOverlap` into an estimate for the inducing family and a scalar integral for the outer parabolic.

For a unitary inducing representation, `continuous_levelSection` gives joint continuity in the coset representative $g$ and the smooth section $f$ of the map to the section $m\mapsto f(gm)$ on the Levi. Induction on a word of right derivatives identifies the derivatives on the Levi with the ambient derivatives in the included directions. The joint continuity criterion for smooth induction then applies to the continuous substitution $(g,f,m)\mapsto ((g,f),gm)$. For an entire Jacquet family with smooth inducing functional, continuity of evaluation at one parameter propagates to every parameter. Composing with the section map and a continuous character gives `EntireJacquet.continuous_outerKernel`.

`BoundedInnerEvaluations` asks that for each direction $\delta$ through $x$ there be one outer parameter $\eta$ for which every flat section has inner evaluations holomorphic on $|z|<2$ and bounded there uniformly in both $z$ and the outer cell variable $n$. The bound may depend on the section. `OuterDecay` requires integrability of
$$
  \exp\operatorname{Re}((\eta-y)H_P(n^{-1}w))
$$
for all $y$ sufficiently deep in the positive cone, with depth allowed to depend on $\eta$. Here $w$ denotes the long representative of the cell.

`BoundedInnerEvaluations.bounds` assumes both estimates, the continuity hypotheses above, measurability of open sets and unitarity of the character. Transporting a flat section from $y$ to $\eta$ leaves its compact restriction unchanged. The identity `level_transport` writes the outer kernel at $y$ as the inner evaluation at $\eta$ times a scalar independent of $z$. Its absolute value is the displayed weight because the character has unit modulus. The same product therefore gives holomorphy and an integrable majorant on each smaller disk, as required by `InnerLineBounds`. This implication does not assert the two input estimates.

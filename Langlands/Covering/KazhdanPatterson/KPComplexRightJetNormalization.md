# The complex simple integral with a varying right argument

Fix the degree parameter \(n\), the diagonal weights \(k\) in rank \(r\),
and adjacent indices \(j=i+1\). Fix compact supports
\(K_a\subset\mathbb R^2\) and \(K_x\subset X\) in the angle and right
variables, with orders \(q_a>2\) and \(q_x\geq0\). The right variable
ranges over the real normed space \(X\).
`KPComplexRightJetNormalizationStatement` gives a family of bounded
operators from order-\(q_a\) test jets supported in \(K_a\) taking values
in order-\(q_x\) test jets supported in \(K_x\), to the right-variable jet
space. This family depends on the fixed data and is holomorphic in
operator norm for \(\operatorname{Re}u>-1\).

On the closed angle rectangle \([0,\pi/2]\times[-\pi,\pi]\), the input
jet represents the angular evaluations of a smooth complex principal-series
section at each right point, multiplied by \((-1)^{k_i}\) and the Fourier
phase of order \(k_j-k_i\). For \(u=s_i-s_j\) with positive real part, the
output at each right point is the simple-reflection integral against
Euclidean area multiplied by the entire reciprocal of Tate's complex
gamma factor at \(n(u+|k_j-k_i|/2)\).

This is a finite-jet form of the simple-reflection pole cancellation in
Kazhdan and Patterson, *Metaplectic forms* (1984), §I.6, pp. 101–102,
Proposition I.6.1 and the measure remark after Lemma I.6.2. At the same
gamma argument and with the same chart kernel, Tate's reciprocal factor
and Euclidean area give \(\pi/2\) times the paper's normalized integral.

The sine coordinate preserves smoothness of the angular chart at the edge
of the disk. Its inverse, arcsine, is continuous on the real line and smooth
on the open signed radial interval. The cleared polar jet numerator
therefore applies with clearing polynomial \(4u(u+1/2)\). Each right point
gives a scalar test whose disk amplitude comes from the smooth section
there. The Banach-valued polar continuation, applied to this scalar
amplitude, supplies the normalized extension for that test. The
point-evaluation normalization theorem transfers these cancellations to
the operator on jets. The fixed-section chart identity then identifies
the convergence integral.

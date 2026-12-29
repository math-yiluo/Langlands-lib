# Split averaging and a projected covering trace

Let $E$ be the adelic covering group, $M$ its quotient by the lifted
split centre, and $d:E\simeq\mathbb R_{>0}\times M$ the isomorphism
`kpTraceCoverSplit` given by determinant norm and quotient projection.
For a compactly supported continuous kernel $k$ and Haar measures
$\alpha,\mu$ on these factors, define

$$
 F(m)= n^{-1}\int k(d^{-1}(t,m))\,d\alpha(t), \qquad
 s= n^{-1}\frac{(d^{-1})_*(\alpha\times\mu)}{dz}.
$$

Here $dz$ denotes `coverHaarMeasure`. `coverSplitKernel` and
`coverSplitScale` implement these formulas using the degree normalization
of `kpTraceNormalizedSplit`. The kernel is continuous and compactly
supported by `kpTraceNormalizedSplit_test`. The formula for the average
over lifted scalars in `kpTraceCoverSplit_average` gives preservation of
anti-genuineness by centrality. The scalar is nonzero by positivity of
Haar measure comparison. Since the right action factors through $M$,
`kpTraceSplitOperator.full` identifies the operator of $F$ with $s$ times
the integral of $k$ in the original automorphic representation.

Take a `CoverPeriodModel` for this representation on the quotient of
$M$ by the rational subgroup $\Gamma$. If the automorphic measure is
finite and nonzero and $\mu$ is two-sided, `volume_finite` shows that
the compatible measure $\rho$ on $\Gamma\backslash M$ is finite. The
homeomorphism `kpSplitCentreAutomorphicHomeomorph` carries the original
measure to a finite nonzero right-invariant measure. The comparison
`exists_pos_smul_eq_of_rightInvariant_quotient` expresses $\rho$ as a
positive finite multiple of this pushforward.

Suppose $T$ acts by $a$ times the integral of $k$, with $a\ne0$.
`split_convolution` transports $(s/a)T$ to convolution by $F$ via the
model's unitary equivalence. If restriction of the input of $T$ by the
orthogonal projection onto $P$ gives a trace-class operator of trace $z$,
`split_period_limit` applies `IsKPProjectedTrace.period_limit` on the
finite-volume quotient. On measurable compact cutoffs whose omitted
volume tends to zero, integrate the geometric diagonal of $F$ and
subtract the integral of the cell diagonal of the transported $(s/a)T$
with input projected to $P^\perp$. The difference tends to $(s/a)z$.
Only the projected summand is required to be trace class.

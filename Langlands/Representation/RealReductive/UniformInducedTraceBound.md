# Uniform bounds on finite diagonal sums of integrated actions

`InducedTrace.entire_integrated_trace` gives a criterion for the traces of a
family of representations on a fixed complex Hilbert space to be entire.
The parameter runs over a finite-dimensional complex normed space. Each
representation has continuous action. The diagonal coefficients are entire,
and the operator norms are bounded on products of compact sets in the
parameter and group variables. The remaining hypothesis is a common
Hilbert basis and a uniform square-sum estimate for integration on a compact
group mapping continuously into the given group. For every smooth compactly
supported test, the integrated operators are trace class and their trace
is complex differentiable everywhere.

## Estimate on a fixed compact set of parameters

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 10.2,
printed pp. 334–335, bounds the matrix entries using the multiplicity
estimate and a central differential operator on the compact group. The
summability criterion in (10.1)–(10.2) and the connected compact groups in
Lemmas 10.3–10.4 motivate the uniform control needed here. We derive it
using the compact averaging argument of `CompactAveragedIntegration` and
the factorization theorem of Dixmier and Malliavin. In particular the proof
does not require connectedness of the averaging group or a reduction to
its identity component.

Write $j:K\to G$ for the homomorphism, $dk$ for probability Haar measure,
$\mu$ for left Haar measure on $G$, and $b_i$ for the common basis. For a
continuous compactly supported weight $a$ put

$$
 D=j(K)\operatorname{tsupp}(a),\qquad
 A_z(g)=\int_K a(j(k)g)\pi_z(j(k))\,dk .
$$

Here operator integrals act vector by vector. The compact estimate gives
$\sum_{i\in s}\|A_z(g)b_i\|^2\le C L^2$ for every finite $s$, where
$|a|\le L$. Suppose $\|\pi_z(g)\|\le B$ on the chosen parameter set times
$D$. Composition on the right with $\pi_z(g)$ costs at most $B^2$ in
the square sum. By left invariance and Fubini, the integral of
$A_z(g)\pi_z(g)$ over $D$ acts as $T_z(a)=\pi_z(a)$. Indeed the translated
weight vanishes off $D$. Applying the integral norm inequality to the
finite Hilbert sum indexed by $s$ gives `compact_average_bound`,

$$
 \sum_{i\in s}\|T_z(a)b_i\|^2\le
 \big(\sqrt{B^2 C L^2}\,\mu(D)\big)^2.
$$

Dixmier and Malliavin, *Factorisations de fonctions et de vecteurs
indéfiniment différentiables* (1978), Theorem 3.1, p. 6 of the English
translation, give a finite decomposition $f=\sum_j a_j*b_j$ of a smooth
compactly supported test into convolutions of such tests. Lean uses
`exists_eq_sum_gardingKernelConvolution` with the whole group as the
neighborhood. All factors are fixed independently of $z$. The individual
trace-class assertion follows from `isTraceClass_of_integrated_hilbertSchmidt`
and the compact averaging criterion for Hilbert–Schmidt operators.

For uniformity, use the same convolution argument with explicit bounds.
If $A,D'$ have squared Hilbert–Schmidt bounds $M,N$, then the sums of
$\|A^*b_i\|^2$ are also bounded by $M$. The inner product inequality and
$uv\le u^2+v^2$ bound each finite diagonal sum of $AD'$ in absolute value
by $M+N$ (`diagonal_bound`). Apply this to each pair of integrated factors
and sum the resulting bounds. No restriction on the compact types of $f$
enters the estimate.

## Holomorphic limit

`differentiable_diagonal` uses linear coordinates on the parameter space.
The scalar integral for a diagonal entry can be restricted to the compact
support, which has finite measure. The integrand is measurable in the group
variable and entire in the parameter. For a vector $x$ it is bounded by
$|L|\,|B|\,\|x\|^2$ on compact parameter sets, with $B$ taken on the
support. Thus `differentiableOn_integral_of_bounded` applies.

By `operatorTraceBasis` the net of finite diagonal sums converges pointwise
to the trace. `differentiable_limit` shows that its uniform bounds on compact
sets suffice. Around each point the bound on the closed ball of radius
three bounds the derivatives on the closed unit ball by Cauchy's estimate.
Convexity gives equicontinuity there, hence uniform convergence by the
compact-domain equicontinuity theorem. The holomorphic limit theorem on
the open unit ball gives differentiability at the point. This works for a
basis of arbitrary cardinality.

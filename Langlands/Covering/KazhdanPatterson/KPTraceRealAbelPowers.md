# Real triangular transforms of convolution powers

Write $U F$ for the unipotent average of `KPTraceRealUnipotentConvolution`.
The transform `RealTriangularLift.abel` is

$$ B F(t)=w(t)U F(t),\qquad w(t)=\prod_{i<j}\exp(t_i). $$

Each upper entry in row $i$ is scaled by $\exp(t_i)$ on multiplying the
unipotent matrix by the diagonal on the left. The product is a character,
so multiplication by $w$ preserves the additive convolution recursion.

`IsRealAbelSequence c B` expresses the recursion $B_{n+1}=c(B_0*B_n)$
on $\mathbb R^m$. Here $B_n$ corresponds to $n+1$ factors.
`exists_linear_abel_factor` proves this recursion for the transforms of
positive convolution powers of orthogonally bi-invariant functions on real
$\mathrm{GL}_m$, with a fixed positive factor. Use the Haar factorization with
orthogonal probability measure and apply the scalar unipotent convolution
formula. Left invariance persists through further convolutions.

`exists_spin_abel_factor` gives a fixed positive factor for spin radial tests
supported in an open subgroup factored as the lifted positive triangular group
times the compact spin image, under `HasSpinReflections` and the continuity and
Haar hypotheses in the theorem. Use the restricted Haar formula with spin
probability measure and the scalar identities of `KPTraceSpinAverage` for
the test and its powers. The integral of the two compact factors is the
reciprocal of `realSpinDegree m` by `KPTraceSpinOrthogonality`.

Finally, `IsRealAbelSequence.double` compares sequences with factors $c,d$
where $d>0$. If $B_0(t)=a C_0(2t)$, then

$$ B_n(t)=a^{n+1}\left(\frac{c}{d\,2^m}\right)^n C_n(2t). $$

The proof uses the recursion and the Jacobian $2^{-m}$ of the change of
integration variable $s\mapsto 2s$ at each induction step.

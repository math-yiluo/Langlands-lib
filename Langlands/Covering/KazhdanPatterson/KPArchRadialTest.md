# Smooth radial tests with matching complex Abel integrals

In `Langlands.KazhdanPatterson.KPArchRadial` write $A(T)=T^{\mathsf t}(T^{\mathsf t})^*$.
For $n>0$, `radialHeight` on invertible complex matrices of size $k$ is
\[
 H_n(T)=\Re\operatorname{tr}(A(T)^n)+\Re\operatorname{tr}(A(T^{-1})^n).
\]
With $\theta=$ `Real.smoothTransition`, $C$ real and $W_n$ the weight of
`KPArchNormalizedWeight`, put
\[
 B_{n,C}(T)=\theta(C-H_n(T)),\qquad F_{n,C}(T)=W_n(T)B_{n,C}(T)
\]
on invertible matrices, extending both by zero. These are `radialCutoff`
and `weightedRadialCutoff`, with values in the complex numbers. They are smooth
as functions of the real matrix coordinates and compactly supported. On
invertible matrices they are real, nonnegative, invariant under inversion
and biunitary, with strictly positive real part wherever $H_n(T)<C$.

For every diagonal $a$ with no zero entry, `abelIntegral_weightedRadialCutoff`
proves
\[
 \operatorname{abelIntegral}(a,F_{n,C})=
 \operatorname{abelIntegral}(a^n,B_{1,C}).
\]
The power on the right acts on each diagonal entry.

The construction uses power sums because they can be evaluated by smooth
matrix operations and behave simply under powers of the singular squares.
Unitary diagonalization, cyclicity of trace and the reciprocal rule of
`KPArchSingularInversion` give $H_n(T)=\sum_i x_i^n+\sum_i x_i^{-n}$
for positive squared singular values $x_i$. Thus $H_1(S)=H_n(T)$ if $S$
has squared singular values $x_i^n$. This gives the matching condition of
`abelIntegral_pow` after multiplication by $W_n$.

If the cutoff is nonzero then both $x_i$ and $x_i^{-1}$ are at most
$M=\max(C,1)$ since their $n$th powers are bounded by the height. Hence
the support is contained in the compact set `singularBox` for $[M^{-1},M]$,
which consists of invertible matrices. Both functions therefore vanish in
a neighborhood of every singular matrix. At invertible matrices the trace
polynomials, smooth inversion in a normed algebra, smooth transition and
smoothness of $W_n$ prove the asserted regularity.

# Splitting the kernel to compute the p-part of the degree

`Langlands.AbelianScheme.isogenyTorsionKernelOrder` proves
`IsogenyTorsionKernelOrderStatement`. Its input is an isogeny $f:A\to B$
over an algebraically closed field where every prime-to-$p$ integer is nonzero.

## The product of the two torsion kernels

Write $K=\ker f$ and $K_a=\ker(A[a]\to B[a])$. On any test scheme the
inclusion `inc` identifies $K_a$ with the points of $A$ killed both by
$f$ and by $a$. The lemmas `kill`, `zero` and `lift_level` give these
conditions and their sufficiency using the two defining kernel squares.

Suppose $ab$ kills $K$ and $ua+vb=1$. The maps $[b]$ and $[a]$ on $K$
factor through $K_a$ and $K_b$. In `split` they give a pullback over the
base. In multiplicative notation a pair of points $(y,z)$ has the unique
lift $z^u y^v$, by the Bézout relation. This construction uses all test
schemes so it applies even when these kernels have infinitesimal parts.

## Passing to ranks

The finite flat rank of $f$ is constant since $B$ is connected. Pulling
back along the unit identifies it with the rank $d$ of $K$.
`GroupScheme.multiplication_finrank_eq_one` shows that $d$ kills $K$.
Write $d=p^{v_p(d)}m$ with $p\nmid m$. For $n\ge v_p(d)$ the preceding
construction applies with $a=p^n$ and $b=m$. The finite kernels are flat
over the field. The lemma `rank_mul` computes the rank of the product
by base change and `finiteFlatConstantRankComposition`.

Finally $K_m$ is closed in the finite étale $A[m]$. Its structure map is
formally unramified and flat of finite presentation, hence étale. Its
rank counts its geometric points. If $p$ divided this number, Cauchy's
theorem would produce a point of order $p$ killed by $m$, contradicting
$p\nmid m$. Thus the valuation of the product is the valuation of the
rank of $K_{p^n}$ alone.

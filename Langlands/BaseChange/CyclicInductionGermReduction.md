# Reduction to principal-unit germ comparisons

This is the minimal-factor reduction of Waldspurger (1991), VIII.1, in
multiplication coordinates. Write $K/F$ for the field of the multiplication
chart, $E/F$ for the unramified Galois intermediate extension, $r=[E:F]$,
$m=[K:E]$ and $N=rm<p$. The character is continuous with kernel the norm
subgroup. Use integral bases of $E/F$ and $K/E$, a cyclic generator and a
unit on which the generator acts by $(-1)^{m(r-1)}$. Both maximal compact
subgroups have volume one, the centralizer measures have equal ambient
pushforwards under restriction, and the quotient measures are compatible.

`CyclicInductionPrincipalGerms` specifies the coefficient identity
$\Delta g_F(\beta)=g_E(\beta)$ for primitive principal units in $K$ with
regular semisimple restriction, using slope zero and scaling units one.
It quantifies over intermediate fields and does not impose a rank bound.

`CyclicInductionGermReductionStatement` considers a primitive $z\in K^\times$
with regular semisimple restriction. Write $m=es$ and let the determinant
order over $E$ be $ds$, with $e>0$ and $\gcd(e,d)=1$. For any two scaling
units of order $-d$ and the given compact germ expansions, it asserts the
same coefficient identity for every partition of $s$, assuming the
principal-unit comparison over $F(\delta)$ for every decomposition
$z=\delta y$ with $y$ principal. This hypothesis includes the same rank
when a scalar $\delta$ is possible.

`cyclicInductionGermReduction` takes a simultaneous minimal factorization
using the tame rank bound. The two normalized orders agree by comparison
with the orders on the integral closures. The determinant-order theorem
recovers the minimal denominator as the rank divided by the gcd of rank
and absolute determinant order. Thus the given denominator agrees with it,
and cancellation gives the same numerator and partition size. The proof
applies `cyclicInductionMinimalGermStep` at these parameters. For its lower
comparison, put $D=F(\delta)$ and regard $ED$ as an intermediate field of
$K/D$ by extending scalars. Lower regularity gives $D(y)=K$, and the
maximal ideal criterion makes $y$ principal in $K$. Compositum arithmetic
and the kernel formula for the character composed with the norm give the
unramified and character hypotheses over $D$. The assumed principal-unit
identity now applies directly to the descended bases, measures and germs.

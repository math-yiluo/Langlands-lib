# The kernel contribution to a relative index

`Langlands.Ngo.Nonstandard.kernelIndex` proves
[`KernelIndexStatement`](HaarIndex.md) for a homomorphism $f:G\to H$ of
arbitrary groups. Suppose $L\le U$ and $f$ is injective on $L$. Set
$K=U\cap\ker f$ and $T=f^{-1}(f(L))\cap U$.

The map $k\mapsto kL$ is a bijection from $K$ onto the left cosets of $L$
in $T$. Indeed, if $kL=k'L$, then $k^{-1}k'\in L$ maps to the identity,
so injectivity on $L$ gives $k=k'$. For $t\in T$, choose $l\in L$ with
$f(l)=f(t)$. The element $tl^{-1}$ belongs to $K$ and represents $tL$.
This proves $[T:L]=|K|$ using `Nat.card_congr`. No normality assumption
on $L$ is needed.

Apply `Subgroup.relIndex_inf_mul_relIndex` with the subgroups $L$,
$f^{-1}(f(L))$ and $U$. Since $L\le f^{-1}(f(L))$, this gives the tower
formula for $L\le T\le U$. The second factor is $[f(U):f(L)]$ by
`Subgroup.relIndex_comap`. Thus
$$
 [U:L]=[T:L][U:T]=|U\cap\ker f|\,[f(U):f(L)].
$$
Both the bijection and the tower argument work with the natural number
convention that an infinite cardinality or index is recorded as zero.

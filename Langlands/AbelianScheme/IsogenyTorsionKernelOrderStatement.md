# The p-part of an isogeny degree at finite level

Let $f:A\to B$ be an isogeny of abelian schemes over an algebraically closed
field in which every integer prime to $p$ is nonzero. This covers both
characteristic zero and characteristic $p$. Write $d$ for the rank of the
finite flat morphism $f$ at any point of $B$. For $n\ge v_p(d)$,
`IsogenyTorsionKernelOrderStatement` asserts

$$
v_p(\operatorname{rank}\ker(A[p^n]\xrightarrow{f}B[p^n]))=v_p(d).
$$

Both ranks are scheme-theoretic. The bound comes from annihilation of the
full kernel by its rank, which allows the prime-to-$p$ factor to be split
off using Bézout's identity. Only this complementary factor needs to be
étale. This is an internal consequence of finite flat group scheme theory
for comparing isogeny degrees with integral realization maps.

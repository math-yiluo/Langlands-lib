# Chambers adjacent at a prescribed root of a compact Cartan

For a root $\beta$ of a compact Cartan $\mathfrak t$,
`exists_adjacent_positiveSystems` gives a finite set $S$ containing neither
$\beta$ nor $-\beta$ such that both $S\cup\{\beta\}$ and $S\cup\{-\beta\}$
are positive systems in the sense of `HarishChandraParameter`. This supplies
the two chambers used to test character identities at an inverse Cayley root.

`IsGenericCompactRootWall` means that $X$ is killed by $\beta$ and by no
root outside $\{\beta,-\beta\}$. To find such an $X$, suppose that the
kernels of the remaining roots cover $\ker\beta$. By `finite_cartanRoots`
and the finite subspace union lemma, one of these roots $\gamma$ vanishes
on that entire kernel. Put $N$ equal to the compact coroot generator of
$\beta$. Its value under $\beta$ is $2i$ by
`compactCartanCorootGenerator_value`. Applying $\gamma$ to
$Y-\frac12\operatorname{Im}(\beta(Y))N$ and using the pure imaginary root
values gives $\gamma=\frac12\operatorname{Im}(\gamma(N))\beta$.
This contradicts `hasReducedCartanRoots`.

Take $S$ to be the roots with positive imaginary part on $X$. Along
$X+sN$ for small positive $s$, the value of $\beta$ has positive imaginary
part. The roots outside the pair retain their signs simultaneously by
continuity and finiteness. This proves regularity and identifies the positive
system exactly. Applying the same argument with $-\beta$ gives the second
system with the same $S$.

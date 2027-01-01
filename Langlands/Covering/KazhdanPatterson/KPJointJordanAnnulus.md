# A logarithmic integral for archimedean dilation

At an infinite place $w$, put $m=w.\mathrm{mult}$ and take any additive
Haar measure $\sigma$ on the completion. Write $B$ for the open unit ball.
The weight `jordanLocalLog` is $\log(\|y\|^m)$. On nonzero elements,
`jordanLocalLog_unit` identifies it with the logarithm of the adelic
norm of the idèle supported at $w$, using `jordanArchNorm`.

For $0<\|y\|\le R$ and $c\in\mathbb C$, `integral_jordan_annulus` proves
$$
\int_B \|z\|^{-m}\,\mathbf 1_{\|y\|<\|z\| R}\,c\,d\sigma(z)
=\sigma(B)\bigl(\log(R^m)-\log(\|y\|^m)\bigr)c.
$$
The region arises by dilating the radius $R$ ball in the inner integral
of `jordanArchPrimitive`. The reciprocal power is the inverse of the
normalized absolute value.

The proof first treats an arbitrary nontrivial finite dimensional real
normed space of dimension $d$. On the annulus $a<\|z\|<1$ with $a>0$,
Mathlib's `integral_fun_norm_addHaar` reduces the radial integral of
$\|z\|^{-d}$ to $d\sigma(B)$ times the integral of $1/r$ from $a$ to $1$.
The latter is $-\log a$. The specialization uses `finrank_completion`
from `InfiniteAdelicTangentComplexification` and $a=\|y\|/R$.

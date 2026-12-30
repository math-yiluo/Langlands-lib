# The Abel kernel of a covering test on the diagonal roots

Let $z$ belong to the ordinary norm-one diagonal group and write $B(z)$
for the $n$th power of a lift to the covering split quotient. This is
well defined since the central kernel has exponent dividing $n$. Put
$W(x)=\texttt{jordanLiftShear}(x)$ for an adèle $x$.
`splitCoverAbelKernel` evaluates a compact covering test $u$ at

$$
 \widetilde k^{-1} B(z) W(x) \widetilde k
$$

for $k$ in the standard compact subgroup. The conjugate is independent
of the lift of $k$. Joint continuity follows from the continuity of
lifted conjugation, lift powers and the lifted shear. Projection of
the support, followed by compact conjugation and the inverse Borel
chart, gives fixed compact sets containing $z^n$ and $(x,k)$ whenever
the kernel is nonzero.

On the rational diagonal with entries $s$, the term $B(z)$ equals the
rational lift of the diagonal with entries $s^n$. A scalar power with
common entry $a$ therefore gives precisely $u$ on `jordanCoverOrbit`
at $a$. For a regular power, put $t=s^n$ and $r=t_0/(t_0-t_1)$.
Conjugating the rational lift of $t$ by $W(rx)$ on the right and its
inverse on the left gives the lift of $t$ times $W(x)$. The proof first
rewrites the ordinary shear identity at $x/n$ as a conjugation of a
shear by the diagonal. Equivariance of the lift power and additivity
of $W$ then give the required equality in the cover.

For a regular pair $s$ with regular power, `splitPowerTest_abel`
identifies the ordinary orbit test of `splitPowerTest` on
`splitAbelOrbit` for $t$ with the covering kernel at $s$. This uses
the orbit prescription on the chosen root and an arbitrary lift of
$k$. Finally `splitOrbital_eq_both_abel` applies the same measure
identity to both weighted integrals. The ordinary shear is scaled
using $s$, the covering shear using $t$. The positive measure factor
is common to the two formulas for all pairs, tests and continuous
weights, by invariance of additive Haar measure under principal
scalings.

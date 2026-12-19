# Comparing continued Jacquet functionals on one section

`Langlands.Endoscopy.GenericIntertwining.jacquetComparison` proves
`JacquetComparisonStatement`. The Levi equivalence $e$ is required only at
zero. The two families may use different compact subgroups and different
regions of convergence and continuation.

Apply `JacquetCell.Continues.eval_zero` separately to the two given flat
families. Each scalar evaluation is analytic and agrees with the prescribed
integral on the corresponding nonempty open region. Uniqueness of analytic
continuation on each connected domain gives
$$\Omega_0(f_0)=b(0),\qquad \Omega'_0(f'_0)=b'(0).$$
In particular, $b'(0)\ne0$ implies $\Omega'_0\ne0$.

The induced map $I(e)$ intertwines the group actions, so
`Whittaker.functionalsComap` gives a $(U,\chi)$-functional
$\Omega_0\circ I(e)$ on the induced representation of $\pi'_0$.
By the dimension hypothesis and `finrank_eq_one_iff_of_nonzero'`, this
pullback equals $a\,\Omega'_0$ for some scalar $a$. Evaluate at $f'_0$ and
use $I(e)f'_0=f_0$ to obtain
$$a\,b'(0)=\Omega_0(I(e)f'_0)=b(0)=b'(0).$$
Cancelling $b'(0)$ gives $a=1$, proving the equality on all sections.

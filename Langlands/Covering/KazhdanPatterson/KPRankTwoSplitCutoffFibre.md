# Split fibres of the translated quotient cutoff

Let $N$ be the determinant-norm-one group of adelic matrices of size two,
$\Delta$ its rational subgroup, and $j$ the period homeomorphism from
$\Delta\backslash N$ to the canonical automorphic quotient. For an adelic
group point $b$, `splitQuotientCutoff` is the pullback by $j$ of the inverse
image of the canonical coroot cutoff under right translation by $b$. This
includes the translation by an infinite point in the ordinary joint period
formula.

The right translator may have arbitrary determinant norm. The intrinsic
decomposition writes $b=c b_1$ with $c$ in the positive central subgroup
and $b_1$ of norm one. For any representative $x$, the point $x b$ has the
same quotient class as $x b_1$ because $c$ commutes with $x$ and disappears
on the left. After transport from matrices to group scheme points, write
$y=x b_1$ for `translatedBase`. By the formula for $j$ on representatives
and the identification of the canonical cutoff with the image of the
norm-one quotient cutoff, `mem_splitQuotientCutoff` tests membership by
applying the full rational height inequalities to $y$.

Put $W_b(x)=z(y)+z(wy)$, using the normalized height and rational swap from
`KPRankTwoSplitHeightLine`. This `translatedWeight` is continuous and
invariant under left multiplication by diagonal elements of $N$.
For $x$ in any fixed compact subset of $N$ and all sufficiently large $R$,
`splitCutoffFibre_interval` identifies the parameters $t$ for which the
class of $a(t)x$ lies in `splitQuotientCutoff` as
$$
[z(wy)-R,R-z(y)].
$$
Here $a$ is `splitAxis`. Indeed the translated base map intertwines left
multiplication and carries the compact subset to a compact set, so the
uniform interval result applies. `integral_splitCutoffFibre` shows that the
indicator of this interval times any complex constant $v$ is integrable
and has integral $(2R-W_b(x))v$ with respect to Lebesgue measure.

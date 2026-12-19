# Proof of the open-cell comparison of Jacquet functionals

`Langlands.Endoscopy.GenericIntertwining.openCellComparison` proves
`Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonStatement`. It
constructs a test section supported in the open cell. Then it applies
`Langlands.Endoscopy.GenericIntertwining.jacquetComparison`, the proof of
`JacquetComparisonStatement`.

Write $\tilde w$ for `c.long`, $N_c$ for `c.domain` and
$\Phi(p,n)=p\,\tilde w^{-1}n$ for the cell map `OpenCell.cellMap`.

## The subgroup $N_0$

$N_0$ is the set of $n\in N_c$ that lie in $K\cap K'$ and satisfy
$\chi(n)=1$. It is open in $N_c$, since $K$ and $K'$ are open and $\chi$ has
open kernel on $N_c$. It is compact: it is closed, being an open subgroup, and
it lies in the preimage of the compact $K$ under the closed embedding
$N_c\hookrightarrow G$. Hence $0<\mu(N_0)<\infty$ for the Haar measure $\mu$
of the cell, and $N_0$ is measurable because $G$ carries its Borel structure.
Since $\tilde w\in K\cap K'$, $\tilde w^{-1}n\in K\cap K'$ for $n\in N_0$.

## The cell section

Choose $v'$ with $\omega'(v')\neq0$. Let $\sigma'$ be the twist of the
inflation of $\pi'_0$ by the half modulus. Some open subgroup of $P$ fixes $v'$
under $\sigma'$: intersect an open subgroup fixing $v'$ under the inflation,
which exists by smoothness, with the open kernel of the half modulus.

`OpenCell.cellFun` is the function equal to $\sigma'(p)v'$ at $\Phi(p,n)$ for
$n\in N_0$ and to $0$ off $\Phi(P\times N_0)$. Since $\Phi$ is injective,
`OpenCell.cellFun_cellMap` gives its value at every point of the cell, and
`OpenCell.cellFun_mul` gives its covariance under $P$. It is locally constant
on the right (`OpenCell.cellFun_locally_constant`):

- near a point of $\Phi(P\times N_0)$ it is constant on the open image under
  $\Phi$ of $p H\times N_0$, where $H$ is the open subgroup of $P$ fixing $v'$;
- $\Phi(P\times N_0)=P\cdot\tilde w^{-1}N_0$ is closed, as a product of the
  closed $P$ and a compact set, and the function vanishes on its complement.

`OpenCell.exists_uniform` makes the local constancy uniform. It covers the
compact $K'$ by finitely many translates $gO_g$ and intersects the $O_g$. It
then uses $G=PK'$ and covariance. `Induction.smoothFunctionOf` turns the
function into a section $f_0$ of $I_P(\pi'_0)$ with
$f_0(\tilde w^{-1}n)=v'$ for $n\in N_0$ and $0$ for the other $n\in N_c$.

## Jacquet integrals along both lines

`Continues.lifts` gives a $K'$-flat family $f'_z$ along $\pi'$ with
$f'_0=f_0$ and a $K$-flat family $g_z$ along $\pi$ with $g_0=I(e)f_0$. Let
$h_z$ be either family. At $\tilde w^{-1}n$ with $n\in N_0$ its value is that
at $z=0$, since $\tilde w^{-1}n$ lies in the compact subgroup. For
$n\notin N_0$ the value at $z=0$ is $0$. `OpenCell.flat_eval_eq_zero` shows
that it stays $0$: write $\tilde w^{-1}n=pk$ with $p\in P$ and $k$ in the
compact subgroup. Then covariance and flatness give
$h_z(\tilde w^{-1}n)=\sigma_z(p)h_0(k)=0$, where $\sigma_z$ is the twisted
inflation of the line at $z$. So
the Jacquet integrand is the indicator of $N_0$ times $\omega(e v')$, resp.
$\omega'(v')$, for every $z$ (`OpenCell.integrand_eq`). Its integral is
$\mu(N_0)\,\omega(e v')$, resp. $\mu(N_0)\,\omega'(v')$
(`OpenCell.hasIntegral`).

## Conclusion

The constant functions $b=\mu(N_0)\,\omega(e v')$ and
$b'=\mu(N_0)\,\omega'(v')$ are analytic. They are equal because
$\omega\circ e=\omega'$, and nonzero. `jacquetComparison` then gives
$\Omega_0\circ I(e)=\Omega'_0$.

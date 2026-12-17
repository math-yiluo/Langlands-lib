# The extremal compact coefficient with both walls cleared

`Langlands.Endoscopy.Real.CompactExtremal` gives an internal Laurent
polynomial construction. It detects a scalar in a compact character
comparison once one knows its Fourier expansion. The construction uses
only the determinant expansion, the two Vandermonde products and a
finite dominance argument.

Index coordinates by $0\leq i<n$. Put $r_i=n-1-i$ (`rho`),
$r'_i=i$, $z^v=\prod_i z_i^{v_i}$ and $A_v=\det(z_i^{v_j})$. Write

$$
 Q=\prod_{i<j}(1-z_i/z_j),\qquad
 D=\prod_{i<j}(1-z_i^2/z_j^2).
$$

Both are normalized to have constant term one. On the torus the zero
set of $D$ includes both $z_i=z_j$ and $z_i=-z_j$. For $p=\binom n2$,
$A_r=(-1)^p z^{r'} Q$ and $A_{2r}=(-1)^p z^{2r'} D$.
In particular $A_{2r}=A_r\prod_{i<j}(z_i+z_j)$. This fixes the sign
of the lowest monomial even when $p$ is odd.

## The two expressions

Multiply the compact characters by $A_r D^{L+1}$. The coefficient
of $z^v$ in the following expressions is respectively `spectralCoeff L a v`
and `geometricCoeff L m v`.

$$
 D^{L+1}\sum_k a(k) A_{k+r},\qquad
 D^L Q z^r A_m.
$$

The first expression comes from the compact Weyl numerators. For the
second, the regular character with constant phase removed is
$(\prod z_i)^{n-1} A_m/A_{2r}$. Multiplication cancels the denominator
and gives the stated power $z^r$ since $(n-1)\mathbf1-r'=r$.
This formula is conditional on the indicated regular character, including
the determinant shift. The calculation in the Laurent ring alone does
not restrict a distribution or extend a regular formula through a wall.

`altCoeff a u v` recovers the coefficient in $\sum_k a(k) A_{k+u}$
by reading the exponent at the inverse permutation in the determinant
expansion. Its sign equals that of the original permutation. For each
permutation the only possible $k$ is $v\circ\sigma-u$. This finite rule
works even for infinitely many nonzero $a(k)$. `clearedCoeff` takes a
subset of `Slot n L`, one slot for each pair $i<j$ in each of $L+1$
labelled copies. Selecting a slot gives a minus sign and the step
$d(e_i-e_j)$ of degree $d=2$, except that the first copy on the geometric
side has $d=1$. The total is `shift`. On the geometric side the input
is the point mass at $m$, $u=0$, and the frequency is first reduced by $r$.

## Isolation proved in Lean

`Dominates k m` tests $\langle w,k-m\rangle\geq0$ on every decreasing
(weakly ordered) integer vector $w$. This is the prefix-sum order with
equal totals, by testing both constant signs and the initial segments,
then decomposing $w$ into its last constant and successive drops.
`Supported` also requires each contributing $k$ to be weakly decreasing.
`Separated m L` requires every gap $m_i-m_j$ for $i<j$ to exceed
$4(L+1)\binom n2$.

`isolate` supposes $u$ weakly decreasing, $k+u$ strictly decreasing
and $k$ dominant over $m$. Let $s$ be any selected subset. Each coordinate
of the shift lies between plus and minus twice the number of slots.
Thus $m+u-\operatorname{shift}(s)$ remains strictly decreasing.
If its permutation is $k+u$, that permutation is increasing, hence the
identity on the finite chain. Now $k=m-\operatorname{shift}(s)$.
Each selected step pairs strictly positively with $r$, contradicting
dominance tested at $r$ unless $s$ is empty. Hence $k=m$.

`coefficients` uses this implication in both finite sums. Only the empty
subset and the identity permutation contribute. At $v=m+r$ the answers
are $a(m)$ and $1$. The argument allows arbitrary integral central twists
and uses no parity or scaling restriction.

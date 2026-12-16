# Dual parameter tests for split odd SO and Sp

`Langlands.Endoscopy.SplitBC.dualStatement` proves
[`DualStatement`](SplitBCStatement.md) in every rank $n$, including zero.
For any group $\Gamma$ and complex representation $\rho$ in the indicated
matrix dimension, the test in each row holds exactly when a single change of
basis puts $\rho(\Gamma)$ in the indicated [dual group](SplitBC.md).

| Test | Dimension | Invariant nondegenerate bilinear form | Determinant | Dual group |
|---|---:|---|---|---|
| `ForOddSO n` | $2n$ | alternating | $1$ | $\mathrm{Sp}_{2n}(\mathbb C)$ |
| `ForSp n` | $2n+1$ | symmetric | $1$ | $\mathrm{SO}_{2n+1}(\mathbb C)$ |

The standard inclusions satisfy their respective tests by taking the change
of basis to be the identity.

## The two congruences

For the untwisted conjugation datum, the automorphism is the identity and
$d=1$. Thus [`parityMatrix`](../Parameter/ParityMatrix.md) identifies parity
$\varepsilon\in\{-1,1\}$ with the existence of an invertible matrix $A$ satisfying

$$
A^t=\varepsilon A,\qquad \rho(\gamma)^t A\rho(\gamma)=A
\quad(\gamma\in\Gamma).
$$

Write $Q$ for `gram` of the dual family. In both cases $QQ^t=I$ since each
row has just one nonzero entry, equal to $1$ or $-1$, in its reversed
column. In dimension $2n$ reversal exchanges the two halves, so $Q^t=-Q$.
In dimension $2n+1$ all antidiagonal entries are $1$, so $Q^t=Q$.
We show that $A=U Q U^t$ for some invertible $U$.

* For sign $-1$, skew symmetry forces the diagonal to vanish over $\mathbb C$.
  The [Darboux theorem](../../GroupScheme/SymplecticMatrix/Darboux.md)
  gives $P A P^t=J$ and $S Q S^t=J$ with two-sided inverses $R$ and $T$
  for $P$ and $S$. The rank inequalities for both inverse products force
  each block size to equal $n$, so both occurrences of Mathlib's $J$ have
  the same indices. Take $U=RS$ with inverse $TP$.
* For sign $+1$, the associated bilinear form of $x\mapsto x^t A x$ has
  matrix $A$ by symmetry and invertibility of $2$. It separates on the left
  because $\det A\ne 0$, and the same holds for $Q$.
  `QuadraticForm.equivalent_of_isAlgClosed` gives an isometry over
  $\mathbb C$. The [Gram matrix comparison](../../LinearAlgebra/GramQuadraticComparison.md)
  converts it into the claimed congruence.

## Determinant and conjugation

The odd special orthogonal group imposes determinant one by definition.
For $g^t Qg=Q$ in the alternating case, choose $P Q P^t=J$ with inverse
$R$ for $P$. Then $P g^t R$ belongs to Mathlib's symplectic group, which
uses the equation $hJh^t=J$. Its determinant is one by
`SymplecticGroup.det_eq_one`. To compare determinants on the two index
types, apply `det_mul_add_one_comm` to $P$ and $(g^t-I)R$. This gives

$$
\det(Pg^tR)=\det(I+P(g^t-I)R)=\det(I+(g^t-I)RP)=\det g.
$$

Thus in either family `mem_points` expresses membership as the isometry
equation together with determinant one.

Set $C=U^t$, so $A=C^t Q C$. For $g=\rho(\gamma)$ and $h=CgC^{-1}$,
the identity $hC=Cg$ gives

$$
C^t(h^t Q h)C=g^t(C^t Q C)g.
$$

Since $X\mapsto C^t X C$ is injective, $h$ preserves $Q$ exactly when $g$
preserves $A$. Also $\det h=\det g$. This proves that the same $C$ works
for all $\gamma$. Conversely, given such a $C$, the invertible matrix
$C^t Q C$ is invariant and inherits the transpose sign of $Q$. The determinant
condition holds pointwise, hence as an equality of characters.

The dimensions, signs and determinants follow AGIKMS,
`agikms-2410-13504-v3-pdf`, §1.5, pp. 19–20, and the matrices follow A.3,
pp. 140–141 (PDF SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The equivalence here is an algebraic consequence of these conventions.
It makes no assertion about the analytic conditions on A-parameters or their classification.

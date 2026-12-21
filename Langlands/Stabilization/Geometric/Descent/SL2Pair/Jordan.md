# A nonsemisimple section of the product of two special linear groups

The example uses the group scheme $G=\mathrm{SL}_2\times\mathrm{SL}_2$.
`coordinates` composes the product equivalence on sections with
`SpecialLinear.BinaryRoot.rationalMatrixEquiv` in each factor. Thus the
following formulas define sections over any commutative ring $R$.

$$
t=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
v=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
c=(t,1),\quad u=(1,v),\quad \gamma=(t,v).
$$

`SL2Pair.JordanStatement` concerns every field $k$ of characteristic zero,
in particular $\mathbb Q$ and its completions. It asserts that $G$ is a
semisimple group and that $\gamma=cu=uc$ with the following properties.

* $c^4=1$ and $c$ is outside the center of $G(k)$. In every matrix
  representation indexed by `Fin n`, the operator of $c$ is semisimple.
* $u\ne 1$ and in every matrix representation with finite index type the
  difference between the matrix of $u$ and the identity is nilpotent.
* $\gamma$ fails the same semisimplicity test as used for $c$.

The fourth power supplies the separable annihilator $X^4-1$ in any
representation. The transvection comes from the additive root group of
the second factor. These two facts explain the choice of elements.

This is a derived example for the ordinary Jordan decomposition underlying
J. Arthur, *A stable trace formula I. General expansions*, §1, pp. 17–19,
(1.1)–(1.3), `arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`,
and *A stable trace formula II. Global descent*, §1, pp. 11–13 and p. 15,
(1.8), `arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`.
The central data for the intended specialization are trivial. The
statement concerns the group elements only. Ellipticity, admissibility,
orbital measures and their distribution basis belong to the passage
from these points to the coefficient formula.

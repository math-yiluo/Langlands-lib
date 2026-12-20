# Geometric coefficients on one semisimple part

`Langlands.Stabilization.Geometric.CoefficientFibreStatement` isolates the
change of basis in James Arthur, *A stable trace formula I. General expansions*,
§1 pp. 16–18, §5 pp. 74–75 (5.3)–(5.5), and §7 pp. 92–97 (7.1)–(7.6) and
Lemma 7.2. The registered PDF is `arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.
This is a derived linear algebra statement. It applies to both the orbital
and the admissible elliptic coefficient equations.

## Distribution spaces and inputs

Let $H$ be a complex test space and $U$ a subspace of its linear dual.
Use two bases $A_\gamma$ and $B_\delta$ of $U$, indexed by $\Gamma$ and $D$.
In the application one takes the distributions with a given semisimple
stable part, combining the rational parts in the decomposition on p. 17.
The first basis is invariant and the second is the **full** endoscopic
basis $\Delta^{\mathcal E}$. In particular the two transfer matrices are

$$
 \Delta(\delta,\gamma)=(A.\mathrm{repr}\ B_\delta)_\gamma,
 \qquad
 \Delta(\gamma,\delta)=(B.\mathrm{repr}\ A_\gamma)_\delta.
$$

Their inverse relations (5.4) and (5.5) express reconstruction first in
one basis and then in the other. No complex conjugation occurs. For
$q:H\to L$ the stable image map, the basis hypothesis says that the
subspace of $U$ annihilating $\ker q$ is spanned by $B_\delta$ for
$\delta\in s\subseteq D$. This is the stable subset of p. 75. No condition
of stability is imposed on the residual distribution.

Write $a$ for the invariant coefficients in this part. Let $p\in P$ index
pairs $(G',\delta')$ with $G'\in\mathcal E^0_{\rm ell}$ and $\delta'$
a stable index for the auxiliary group. The form $t_p\in U$ is the pullback
of $\delta'$ by transfer, $c_p$ its inductively supplied coefficient and
$\iota_p$ the global weight. The indexing type is arbitrary, so repeated
pullbacks are counted separately. The input coefficient vectors $a$ and
$c$ are finitely supported in this part. No basis is required to be finite.
All quotient measures, central characters, discriminants and transfer
normalizations enter through the input forms, coefficients and weights.
In particular one must use the same normalization for the forms in both
matrices, with the orbital factor $|D(\gamma)|^{1/2}$ of p. 17 in the
application.

## Equations and conclusions

`proper` forms $R=\sum_p\iota_p c_p t_p$. Write $r=A.\mathrm{repr}\ R$.
For the quasi-split equation `residual` subtracts $R$ from $\sum_\gamma
a_\gamma A_\gamma$, and `stableCoeff` takes the $B$-coordinates $b$ of the
result. `endoscopicCoeff` forms the $A$-coordinates $E_\epsilon$ of
$R+\epsilon\sum_\delta b_\delta B_\delta$. Here the Boolean $\epsilon$ is
true for the quasi-split branch. In the other branch only $R$ is used.

The statement gives the coordinate equations

$$
 r_\gamma=\sum_p\iota_p c_p (A.\mathrm{repr}\ t_p)_\gamma,
 \qquad b_\delta=\sum_\gamma(a_\gamma-r_\gamma)\Delta(\gamma,\delta),
 \qquad (E_\epsilon)_\gamma=r_\gamma+
 \epsilon\sum_\delta b_\delta\Delta(\delta,\gamma).
$$

It characterizes $b$ uniquely by $E_1=a$ with $b$ as the unknown vector.
The $A$-expansion of $E_0$ on every test equals the weighted sum of the
$t_p$. The $B$-expansion of $b$ equals the difference of the $A$-expansions
of $a$ and $E_0$. For either branch equality of the $A$-expansions of
$E_\epsilon$ and $a$ on all tests is equivalent to $E_\epsilon=a$.
Annihilation of $\ker q$ by the $B$-expansion of $b$ is equivalent to
$b_\delta=0$ for every $\delta\notin s$.

These assertions concern one subspace of linear forms. Applying them
globally requires the distribution bases and transfer laws, the smaller
group coefficients restricted to stable indices, the finite support in
each part, and localization and finiteness on tests across the different
parts. The statement does not assume a global comparison or assert any
of those geometric inputs. This module gives the definitions and states
the result.

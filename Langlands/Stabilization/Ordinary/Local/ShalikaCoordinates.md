# Shalika coordinates on a detecting set

`Langlands.Stabilization.Ordinary.Local.ShalikaCoordinatesStatement`
is the finite-dimensional interpolation and uniqueness step used twice in
Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
printed pp. 31, 33–34 and 36–38 (`arthur-stable-trace-formula-III`,
SHA-256 `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
It isolates the linear algebra behind the representation by an orbital
integral just after (3.4) and (3.7), and the subsequent comparison of
coefficients at singular elements.

## The two applications

In (3.4), the regular variable is $\gamma_v$ near $c_v$ and the coefficients
are $I_M^{\mathcal E}(\rho_v,f_v)-I_M(\rho_v,f_v)$ for
$\rho_v\in R_{c_v}(M_v,\zeta_v)$. In (3.7) the variable is $\delta'_v$
near $d'_v$ and the coefficients are $S^G_M(M'_v,\sigma'_v,f_v)$ for
$\sigma'_v\in\Delta_{d'_v}(\widetilde M'_v,\widetilde\zeta'_v)$.
The same calculation works in the ordinary quotient of the Levi and in
the stable quotient of the auxiliary Levi. Use the measure coordinates of
`SimultaneousTransfer.Tests` throughout, with the discriminant normalization
already in the regular evaluations. Pairing is complex linear, with no
conjugation or additional transfer factor.

## Statement

Fix an orbital family $A$ and a filter $F$ on its regular indices, as in
[`OrbitalGerm`](../../../Endoscopy/Weighted/OrbitalGerm.md). In the two
applications $F$ describes regular indices near the specified semisimple
class. Let $K$ consist of the elements of `A.Q` whose evaluations vanish
eventually along $F$. Let $(b_j)_{j\in J}$ be a finite basis of
`geometricAt A F`, the annihilator of $K$. There is a complex linear choice
$s$ of tests in `A.Test` realizing arbitrary vectors $c\in\mathbb C^J$,
so $b_j([s(c)])=c_j$.

For a germ representative $g$ satisfying `IsGerm A F g`, write $e_i$ for
`A.eval i`. The numbers $q_j(i)$ defined by `shalikaCoord` are the
coordinates of $g(e_i)$ in $b$. Suppose $V$ detects vanishing, meaning that
for each $f\in A.Q$, eventual vanishing of $e_i(f)$ for $i\in V$ implies
$f\in K$. For every $c$ and $f$ the statement gives

$$
 \left(\forall^{\rm ev}_{i\to F},\ i\in V\implies
 e_i(f)=\sum_{j\in J}q_j(i)c_j\right)
 \quad\Longleftrightarrow\quad
 \forall j\in J,\ b_j(f)=c_j .
$$

This permits restriction to strongly ambient-regular indices when they
satisfy `Detects`. The test $[s(c)]$ therefore realizes the indicated germ,
and any test representing it has the prescribed singular values. The
neighborhood may depend on the test.

The linear choice of representatives is an internal strengthening obtained
by splitting quotient maps and using reflexivity of the finite-dimensional
local quotient. The statement takes the finite basis, detection and germ
conditions as hypotheses. It leaves their geometric realization, the
weighted expansions, their cancellation and the construction of a single
uniformly smooth function on the whole Levi separate. It uses neither a
local stabilization identity nor a global theorem.

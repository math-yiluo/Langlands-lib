# Rigidity of marked rotations on signed real planes

`Langlands.Endoscopy.Real.realEllipticEmbedding` proves `RealEllipticEmbeddingStatement`.
Let $e$ and $f$ be charts of the same real quadratic space with sign vectors $s$ and $t$.
If a full orthogonal isometry $g$ intertwines the two rotation actions with the same
torus argument, then $s=t$ and there is a unique tuple of phases $a$ such that
$f(gv)_i=a_i e(v)_i$ for every $v$ and $i$.

## Recovering the multipliers

Write $A=f\circ g\circ e^{-1}$ on the product of complex planes, and write $R(u)$
for coordinatewise rotation by $u$. Applying the intertwining equality to
$e^{-1}(x)$ and taking coordinates in $f$ gives

$$
(A R(u)x)_i=u_i(Ax)_i.
$$

The marking lets us take $u_i=-1$ and $u_j=1$ for every $j\ne i$. If $x_i=y_i$,
this half-turn fixes $x-y$. Hence $(A(x-y))_i$ equals its negative and vanishes.
By real linearity $(Ax)_i=(Ay)_i$. This proves `coordinate_eq`.

Let $\mathbf 1$ have all coordinates one, and let $q$ rotate every plane by
$\mathrm i=\sqrt{-1}$. In `diagonal_apply` we compare $x$ with

$$
y=\operatorname{Re}(x_i)\,\mathbf 1+\operatorname{Im}(x_i)\,R(q)\mathbf 1.
$$

These vectors agree in coordinate $i$. Real linearity and equivariance at $q$ give

$$
(Ax)_i=(Ay)_i=(\operatorname{Re}(x_i)+\mathrm i\operatorname{Im}(x_i))(A\mathbf 1)_i
       =a_i x_i,\qquad a_i=(A\mathbf 1)_i.
$$

## Signs, norms and uniqueness

The two chart identities and the isometry property of $g$ give $B_t(Ax,Ax)=B_s(x,x)$
for the signed forms. For the vector $E_i(z)$ supported at $i$ with value $z$,
`signed_single` evaluates $B_s(E_i(z),E_i(z))=2s_i|z|^2$. Since
$A E_i(1)=E_i(a_i)$, the isometry gives $2t_i|a_i|^2=2s_i$.
In `sign_and_norm` the two choices of each integer unit are considered.
Opposite signs would give a negative squared norm. Equal signs give $|a_i|^2=1$,
so $|a_i|=1$ by nonnegativity.

Thus $a$ belongs to `CompactElliptic m`. Taking $x=e(v)$ gives the formula on the
original space. Evaluating any such formula at $v=e^{-1}(\mathbf 1)$ recovers all
coordinates of $a$, proving uniqueness.

## Scope and sources

This is a linear algebra calculation on real points for the even orthogonal setting
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–196
(`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Kaletha–Mezo, §5.2, p. 32 after (5.2.2)
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`),
use real conjugacy classes of embeddings within a specified stable class. Here the
charts are given. Identifying the stable class attached to a parameter and constructing
the corresponding packet lie outside this comparison.

# Normalized intertwining on the second factor of a product Levi

`Langlands.Endoscopy.GenericIntertwining.ProductLevi.secondNormalized` proves
[`ProductLevi.SecondNormalizedStatement`](ProductLeviSecondFactor.md). Under the
hypotheses of that statement the operator on the product Levi $L\simeq H_1\times H_2$
satisfies

$$
  J(0)\,X(0)(t)=Y(0)\big((\mathrm{id}\otimes J_2(0))t\big)
$$

for every tensor $t$. Here $X(z)$ and $Y(z)$ denote the source and target
identifications `(X z).equiv` and `(Y z).equiv`.

## Reduction to two scalar coefficients

The two sides are linear in $t$. By `TensorProduct.ext'` it suffices to take
$t=f_1\otimes g_0$. The `regular` field of `ProductLevi.SecondLine` gives a family
$g(z)$ with $g(0)=g_0$. Fix $l\in L$ and write $\theta(l)=(l_1,l_2)$. Define

$$
  \tau(b)=(X(0).\mathrm{carrier})^{-1}\big(f_1(l_1)\otimes b\big).
$$

The `carrier` field identifies both inverse carrier maps at every parameter with
this same inverse carrier map at zero. By `ProductLevi.equiv_tmul_eval`, evaluation
of $Y(z)(f_1\otimes J_2(z)g(z))$ at $l$ therefore gives $\tau((J_2(z)g(z))(l_2))$.

The algebraic dual separates vectors by `Module.eval_apply_injective`. For each
linear functional $\ell$ on $V$, use `regular` with $\ell$ and $\ell\circ\tau$.
It makes the two functions

$$
  a(z)=\ell\big((J(z)\varphi_z)(l)\big),\qquad
  b(z)=(\ell\circ\tau)\big((J_2(z)g(z))(l_2)\big),\qquad
  \varphi_z=X(z)(f_1\otimes g(z)),
$$

meromorphic on $\Omega$ and continuous at zero. The private lemma
`eq_at_zero_of_meromorphic_germ` reduces $a(0)=b(0)$ to equality on a punctured
neighborhood of $s$. Indeed, this equality gives $a-b$ infinite meromorphic order
at $s$. Since $s,0\in\Omega$ and $\Omega$ is preconnected,
`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected` gives infinite order
at zero as well. The coefficients thus agree on a punctured neighborhood of
zero, and continuity gives equality at zero itself.

## Comparing the weak Weyl integrals

Work near $s$, away from $s$, where `inner` and `factor` hold and $r(z)\ne 0$.
Apply `inner` to the right translate of $\varphi_z$ by $l$. The intertwining
property of $J(z)$ converts evaluation at the identity into evaluation at $l$.
The resulting Weyl integral has value $r(z)(J(z)\varphi_z)(l)$ and integrand
$\varphi_z(w^{-1}yl)$ on representatives $y$ in the target radical of $L$.

Apply `factor` to $g(z)$ at $l_2$. Its integrand $F_2$ on the second Weyl
quotient has value $g(z)(w_2^{-1}y_2l_2)$ on the class of $y_2$. Write $\rho_L$
for the pullback of $\pi(z)$ to `S.M.subgroupOf L`. By `levi` and `carrier`,
$\tau$ intertwines $\rho_2(z)$ with $\rho_L\circ\iota_2$. Since $\iota_2$ is
continuous, `HasIntegral.map_of_openSubgroup` applies with the whole group as
the open subgroup. Then `hasIntegral_measurePreserving_equiv_iff` transports the
integral along $\kappa$ using `measure`. This gives a weak integral on the Weyl
quotient of $L$ with integrand $\tau\circ F_2\circ\kappa^{-1}$ and value
$\tau(r(z)(J_2(z)g(z))(l_2))$.

For each $y$, `radical` supplies $y_2$ with $\theta(y)=(1,y_2)$, and `quotient`
identifies $\kappa^{-1}([y])$ with $[y_2]$. Since $\theta(w)=(1,w_2)$ by
`representative`, the tensor evaluation formula gives

$$
 \varphi_z(w^{-1}yl)=\tau\big(g(z)(w_2^{-1}y_2l_2)\big).
$$

Thus `hasWeylIntegral_iff_of_formula` writes the first integral with the very
same integrand as the transported one. The closedness of $L$ in $G$ gives local
compactness of $L$. The preimage of the closed subgroup `S.M` under $L\hookrightarrow G$
is closed, so `Plancherel.StandardIntertwining.compactCofinal` gives cofinal
compact open subgroups there. Smoothness of $\rho_L$ follows from
`Langlands.isSmooth_comp`. Hence `HasIntegral.unique` equates the two vector
values. Linearity of $\tau$ and cancellation of $r(z)$ give the equality tested
by $\ell$. This cancellation takes place only in the punctured neighborhood,
so the argument requires no nonvanishing assumption on $r(0)$.

## Relation to the source formulas

In Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv:2410.13504v3, proof of Lemma
6.2.1, pp. 104–105, `2410.13504.tex` lines 7672–7683), the case $i\ne t$ has
$M'\simeq\mathrm{GL}_{k_t}(E)\times G'_0$. The formula uses an identity on the
first factor tensored with the operator for $G'_0$ inside an outer induction.
The theorem isolates this tensor identity for the normalized operators under
`SecondLine`. The outer induction and the pairing factors in that formula are
separate steps. The induction identity cited there is Kaletha–Mínguez–Shin–White,
*Endoscopic classification of representations: inner forms of unitary groups*
(arXiv:1409.3731, §2.7, Lemma 2.7.2, `chap2.tex`, `lem:lirdesc2`, lines 522–525
and 746–753).

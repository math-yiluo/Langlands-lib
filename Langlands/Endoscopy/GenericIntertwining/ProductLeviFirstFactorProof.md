# Normalized intertwining on the first factor of a product Levi

`Langlands.Endoscopy.GenericIntertwining.ProductLevi.firstNormalized` proves
[`ProductLevi.FirstNormalizedStatement`](ProductLeviFirstFactor.md). In the
product Levi $L \simeq H_1 \times H_2$, the Weyl representative has coordinates
$(w_1,1)$. Under the two product identifications the normalized operator acts
on the first factor alone. For every tensor $t$ at parameter zero the formula is

$$
J(0)\bigl(X(0).\mathrm{equiv}(t)\bigr)
= Y(0).\mathrm{equiv}\bigl((J_1(0)\otimes\mathrm{id})t\bigr).
$$

The assumptions include `FirstLine`, closedness of `S.M`, a preconnected set
$\Omega$ containing $s$ and $0$, and nonvanishing of $r$ on a punctured
neighbourhood of $s$. The [second-factor statement](ProductLeviSecondFactor.md)
uses a representative with trivial first coordinate.

## Comparison of the weak integrals

Work near $s$, away from $s$, where `inner` and `factor` hold and $r(z)\ne 0$.
Fix a pure tensor $f\otimes g_2$, put $\varphi=X(z).\mathrm{equiv}(f\otimes g_2)$,
and write $\theta(l)=(h_1,h_2)$ for the point of evaluation. Applying `inner`
to the right translate of $\varphi$ by $l$ and using the intertwining property
of $J(z)$ gives an integrand $F([y])=\varphi(w^{-1}yl)$ on the Weyl quotient
of $L$, with weak integral $r(z)(J(z)\varphi)(l)$. On the first factor,
`factor` gives $F_1([y_1])=f(w_1^{-1}y_1h_1)$ with weak integral
$r(z)(J_1(z)f)(h_1)$.

Set $c=g_2(h_2)$. The linear map `insertRight c` is
$\tau(b)=X(0).\mathrm{carrier}^{-1}(b\otimes c)$. By `carrier` and `levi`,
$\tau$ intertwines $\rho_1(z)$ with the restriction of $\pi(z)$ along
$\iota_1$ and the identification of `S.M.subgroupOf L` with `S.M`.
`HasIntegral.map_of_openSubgroup` applies with the whole group as open
subgroup. It transports the first integral on $H_1$ through $\tau$.
`hasIntegral_measurePreserving_equiv_iff` then transfers it along $\kappa$
to the quotient for $L$.

For each representative $y$ of the latter quotient, `radical` supplies
$\theta(y)=(y_1,1)$ and `quotient` gives $\kappa^{-1}([y])=[y_1]$.
Thus `ProductLevi.equiv_tmul_eval` gives

$$
F([y])=\tau\bigl(F_1(\kappa^{-1}([y]))\bigr).
$$

The two weak integrals now have the same integrand. The closed subgroup $L$
is locally compact, and `S.M.subgroupOf L` is closed in $L$ by taking the
preimage of `S.M` under inclusion. Hence `openSubgroupContainsCompactOpen`
supplies compact open subgroups cofinal among its open subgroups. Together
with `Langlands.isSmooth_comp` this gives uniqueness by `HasIntegral.unique`.
Evaluating the target identification $Y(z)$ and cancelling $r(z)$ yields
$J(z)\varphi=Y(z).\mathrm{equiv}(J_1(z)f\otimes g_2)$.

## Specialization at zero

`TensorProduct.inductionOn` reduces the claim by additivity to $f_0\otimes g_2$.
Use `regular` to extend $f_0$ to $f(z)$, then evaluate at $l$ and test with an
arbitrary algebraic linear functional $\ell$ on $V$. The same $\tau$ works for
all $z$ by `carrier`, so the first-factor test $\ell\circ\tau$ produces the
coefficient of the target expression. Both coefficients are meromorphic on
$\Omega$ and continuous at zero. Their difference vanishes on a punctured
neighbourhood of $s$, hence has infinite meromorphic order there.
`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected` propagates this
order to zero. The difference therefore vanishes near zero off the centre,
and continuity gives its value zero at the centre. Separation by the algebraic
dual (`Module.forall_dual_apply_eq_zero_iff`) gives equality at every $l$.

## Source and scope

The block permutation case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, proof of
Lemma 6.2.1, pp. 104–105 (`agikms-2410-13504-v3`, `2410.13504.tex`, lines
7632–7645), uses the product $\mathrm{GL}_{k_1+\cdots+k_t}(E)\times G_0$.
Kaletha–Mínguez–Shin–White, §2.7, Lemma 2.7.2 (`kmsw-1409-3731`, `chap2.tex`,
`lem:lirdesc2`, lines 522–525 and 746–753), gives the descent through induction
in stages. The theorem here identifies the operator **inside** the product
Levi in that application. The matching measures, common normalizing scalar
and regularity of the coefficient families enter through the hypotheses.

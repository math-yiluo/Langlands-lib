# Regrouping the regular auxiliary sum after local induction

`RegularInductionStatement` gives the passage from (1) to the sum of the
expressions (3) with coefficient (4) in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VI.6.10, pp. 720–722. It assumes
the local induction formula applied on p. 722 and the identification of
common upper Levi families described there.

Fix a Levi datum $F$ and a finite set of places $V$. The finite sets $I_v$
index possible intermediate Levi subgroups at each place. For one global
parameter, a `RegularInduction` specifies an ambient datum $D$, a finite
set of upper families $Z$ indexed by their split components, and the
finite sets $L_v(Z_v)\subseteq I_v$ allowed below each upper component.
Write $e(Z)$ and $e_v(Z_v,l_v)$ for the global and local
`StableSplitting.factor` values. The local induction hypothesis is
$$
 O_v^{\mathrm{ind}}(Z_v)=\sum_{l_v\in L_v(Z_v)}e_v(Z_v,l_v)O_v(l_v).
$$
The `initial` contribution in (1) is
$$
 i_{\mathrm{Levi}}(D,F)\sum_Z e(Z)\prod_{v\in V}O_v^{\mathrm{ind}}(Z_v).
$$

For a family $l\in\prod_v I_v$, `data l` specifies whether the family
is included at this parameter. An excluded family is compatible with no
upper family. For an included family the given `RegularContribution` $r$
has ambient datum $D$. Its set `r.s.upper` consists exactly of the upper
families with $l_v\in L_v(Z_v)$ at every place. For each such $Z$, the
product $e(Z)\prod_v e_v(Z_v,l_v)$ agrees with the real stable descent
term `r.s.term` mapped to $\mathbb C$. These hypotheses express the
indexing and normalization of the factors before summation.

The `grouped` contribution for $l$ is zero for an excluded family and
otherwise equals the coefficient `r.s.coefficient` of (4), mapped to
$\mathbb C$, times $\prod_v O_v(l_v)$. The first conclusion equates
`initial` with the sum of `grouped` over all $l$. The second conclusion
sums this identity over a global parameter set, with the sum over $l$
on the outside on the right. It requires finite support in the parameter
for each fixed $l$. The parameter set itself may be infinite.

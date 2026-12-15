# Reciprocal Weyl factors at even principal levels

Write $d=r+1$, let $F$ be a nonarchimedean local field of characteristic zero with residue cardinality $q$, and let $K_j$ denote the principal subgroup of level $j$ in $\mathrm{GL}_d(F)$. Write $\Delta$ for `kpWeylDiscriminantFactor`. The theorem `PrincipalLayer.principalWeyl` proves `PrincipalLayer.PrincipalWeylStatement`. Given any Borel Haar measure $\mu$, there is $C\geq 0$ such that for every integer $m>0$,

$$
\int_{K_{2m}} \Delta(g)^{-1}\,d\mu(g)=\mu(K_{2m})\,C q^{md(d-1)}.
$$

The proof uses the additive probability coordinates of `KPPrincipalHaar` and the scalar shift calculation of `BaseChange.weylDiscriminant_mul_det_pow_eq_of_add_scalar`. For a uniformizer $u$ and an integral matrix $X$, put $b=1+u^2 X$ and $t=u^{2j}$. The level $2(j+1)$ chart gives $tb+(1-t)I$. For regular semisimple $b$, its Weyl discriminant in absolute value equals that of $b$ times $|t|^{d(d-1)}$, since both chart values have unit determinant and scalar multiplication preserves the group Weyl discriminant. The normalization of $u$ follows from the order of an irreducible integer, as in `KPPrimeShiftWeyl`.

The conull regular locus pulls back to a conull set for the level two chart. Local integrability of the reciprocal factor from `BaseChange.generalLinearInverseDiscriminantLocalIntegrability` permits the integral substitutions. The constant $C$ is the level two average divided by $q^{d(d-1)}$.

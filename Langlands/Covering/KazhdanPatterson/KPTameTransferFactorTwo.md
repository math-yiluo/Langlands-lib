# The character sign and the second cyclic induction factor

`kpTameTransferFactorTwo` proves `KPTameTransferFactorTwo`. Let $E/F$ be a cyclic extension of nonarchimedean local fields of characteristic zero, of degree $d$ with generator $\sigma$. Assume $F$ contains a primitive $n$th root of unity and $n>0$ is prime to the residue characteristic. Let $y$ generate $E$ over $F$ with $y^n=x$ a unit in the ring of integers of $F$. Fix a basis and use restriction of scalars to write $s$ for the image of $yI_m$ and $u$ for the image of $z\in\mathrm{GL}_m(\mathcal O_E)$. Assume $g=su$ is regular elliptic with topological Jordan decomposition $(s,u)$ and $u$ is regular semisimple.

Let $\chi$ be an unramified complex character of $F^\times$ with kernel the norm subgroup of index $d$, and let $\kappa$ be its circle-valued realization. Take a unit $e_0$ of the ring of integers of $E$ satisfying $\sigma e_0=(-1)^{m(d-1)}e_0$. Write $R$ for `kpRootSumDiscriminant g.val`, assumed nonzero when $d$ is even. Then `inductionTransferFactorTwo κ σ d e₀ z` equals $\chi(R)$ for even $d$ and $1$ for odd $d$.

## Derivation

The scalar existence theorem `exists_transferFactorTwo_scalar` gives $a\in F^\times$ mapping to $e_0$ times the cyclic resultant product of $z$. The transfer factor is $\kappa(a)$. Write $v$ for the multiplicative valuation on $E$. By `EllipticStar.cyclicOppositeResultant` there is a $w\in E$ such that

$$
v(a)^2=v(N_{E/F}w)^2\left(\prod_{j\ne 0,\ j=-j}v(\operatorname{Res}(P_z,P_{\sigma^j z}))\right)^d,
$$

where $P$ denotes characteristic polynomial and indices are taken modulo $d$. The product is empty for odd $d$.

For even $d$, the injective Kummer character $\tau\mapsto\tau(y)/y$ gives $d\mid n$ and identifies the displayed indices with those for which $\sigma^j(y)=-y$. In particular $n$ is even and $2$ is a unit. By `EllipticStar.cyclicRootSumNorm` applied to $yz$, the norm of the product of resultants against all its negative conjugates is $2^{md}\det(g)R^2$. The determinant is a unit by the determinant formula for restriction of scalars. The valuation of a norm in $E$ is the $d$th power of the original valuation.

For the displayed indices, homogeneity removes the common scalar $y$ from the two blocks without changing the valuation. For every other index, $y$ and $-\sigma^j(y)$ are distinct units with the same $n$th power, so injectivity of reduction on tame roots of unity separates their residues. The embedding by restriction of scalars reflects convergence of the residue-characteristic powers, and entrywise Galois action preserves it. Thus `EllipticStar.unipotentResultant` gives valuation one for these other resultants. The parenthesized product raised to $d$ is consequently $v(R)^2$.

Taking square roots in the ordered value group gives $v(a)=v(N_{E/F}w)v(r)$ with $r=R$ in even degree and $r=1$ in odd degree. Hence $w$ is nonzero and $a/(N_{E/F}w\,r)$ is a unit in the ring of integers of $F$. The character is trivial on this unit and on the norm, proving the formula.

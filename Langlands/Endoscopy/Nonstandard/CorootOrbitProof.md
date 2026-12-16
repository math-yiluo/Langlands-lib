# The corrected coroot orbit identity

`corootOrbit` proves [CorootOrbitStatement](CorootOrbit.md) for every
`SimpleCorootMatching` with finite orbit set $\Omega$. Write $L$ for the
Levi orbits and $b(u)>0$ for the coroot scale on orbit $u$. For a subset
$U\subseteq\Omega$ put $P(U)=\prod_{u\in U} b(u)$.

[fixedOrbitIndex](FixedOrbitIndex.md) gives the two indices used in
[CommonAction.coefficient](LatticeCoefficient.md). For the full and Levi
coroot lattices $R_i$ and $R_i^M$, respectively, these are

$$
 [R_2^\Gamma : j_*(R_1^\Gamma)] = P(\Omega), \qquad
 [(R_2^M)^\Gamma : j_*((R_1^M)^\Gamma)] = P(L).
$$

Each orbit contributes one sum of simple coroots to the fixed basis.
In the rational quotient by action differences and Levi directions, the
class of a single simple coroot generates the image for each omitted
orbit. [quotientOrbitIndex](QuotientOrbitIndex.md) proves that the images
$S_1,S_2$ of $j_*R_1,R_2$ are commensurable and gives
$[S_1:S_2]^{-1}=P(\Omega\setminus L)$.

The proof retains both results as the first two conjuncts. For the last
one, `m.positive` makes every factor in $P(L)$ nonzero, so `eq_div_iff`
reduces the comparison with the coefficient to a product identity.
After commuting the factors, `Fintype.prod_subtype_mul_prod_subtype`
splits the product by membership in $L$. Hence

$$
 P(L)P(\Omega\setminus L)=P(\Omega), \qquad
 [S_1:S_2]^{-1}=\frac{P(\Omega)}{P(L)}=\rho.\mathrm{coefficient}(M).
$$

The empty product is one, covering both an empty Levi orbit set and an
empty complement. The order of the fixed indices and the inverse on the
quotient follow Waldspurger's *Errata*, §1 p. 1, for §3.7 p. 140 and
§6.3 pp. 170–172 of *À propos du lemme fondamental pondéré tordu*
([sources and conventions](CorootOrbit.md)). This proves the lattice
comparison in (21). The passage from the centre indices in (20) to the
inverse quotient index is a separate step.

# The rank restriction for a scalar power

Let $N_r$ be the least common multiple of the composite integers from $2$
through $r$, as in `KPHeckeIntegralStatement` for Corollary 5.4 of Kazhdan
and Patterson, *Towards a generalized Shimura correspondence* (1986).
Assume $\gcd(n,N_r)=1$, the field $F$ contains a primitive $n$th root of
unity and $n$ is nonzero in $F$. This module derives consequences for the
scalar powers that occur in the factor fields of `KPIntegralFactorComparisons`.

## One block

`kpScalarPowerRank` proves `KPScalarPowerRank`. Suppose $A$ has positive
size $d\le r$, with $A^n=aI$ for $a\ne0$ having no $n$th root in $F$.
Then the characteristic polynomial is irreducible, $d$ is a prime divisor
of $n$ and $2d>r$.

By `BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero`, the characteristic
polynomial divides $(X^n-a)^d$. For any irreducible factor $p$, its root in
`AdjoinRoot p` therefore has $n$th power $a$. The extension degree is
$\deg p$ by its power basis. It divides $n$ by `Algebra.powerGeneratorDegree`,
and it exceeds one since otherwise the root would come from the base field.
Write $m=\deg p$. If $m$ were composite then $m$ would divide $N_r$. If
$2m\le r$ then $2m$ would divide $N_r$. Both contradict coprimality. Thus
no positive-degree factor of degree at most $d/2$ exists, proving
irreducibility. Applying the same argument to the characteristic polynomial
itself gives the assertions about $d$.

## Product of blocks

`kpScalarPowerRank_product` takes an $F$-linear identification of $F^r$ with
a finite product of $L_i^{d_i}$ for finite extensions $L_i/F$, with $d_i>0$.
Suppose $A_i^{n}=x_iI$ for units $x_i$ of $L_i$. If $x_i$ has an $n$th root
in $L_i$, the binomial splits over $L_i$ by the primitive root hypothesis,
so the characteristic polynomial splits there too. Otherwise the one-block
result applies over $L_i$. Since
$r=\sum_i d_i[L_i:F]$, a block of size $d_i>r/2$ forces $[L_i:F]=1$ and
excludes a second such block. In particular at most one $x_i$ lacks an
$n$th root in its field.

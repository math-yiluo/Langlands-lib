# The product formula with arbitrary centre degree

Let $K$ be totally complex, let $n>0$ admit a primitive root of unity in $K$, and take trace cover data of rank $r+1$ and parameter $c$. Write $D$ for `kpCenterDegree (r+1) n c`. Choose a finite set $V$ containing every finite place where $n$ has absolute value different from one, together with a component at each member. Denote by $f_v$ the `factor` of the associated trace place and use the residue-normalized absolute value at finite places.

`KPTraceDegreeProductStatement` asserts
$$
\prod_{w\mid\infty}\frac{n^{r+1}}D
\prod_{v\in V} f_v \frac D{|D|_v}=1.
$$

## Proof

`KPTracePlace.factor_degree` expands the character lift constant. The resulting local factor $f_v D/|D|_v$ equals $\sqrt{|n|_v}^{\,r+1}/\sqrt{|D|_v}$. All square roots here are positive.

For any natural divisor $m$ of $n$, `kpTrace_sqrt_product` applies the adelic product formula to $m$. Outside $V$ both $m$ and its complementary divisor have absolute value at most one, and their product has absolute value one. At each infinite place the multiplicity is two. Taking positive square roots therefore gives $\prod_{w\mid\infty}m\prod_{v\in V}\sqrt{|m|_v}=1$. `kpTraceDegreeProduct` divides the $(r+1)$st power of this identity for $n$ by the identity for $D$, using `kpCenterDegree_dvd`.

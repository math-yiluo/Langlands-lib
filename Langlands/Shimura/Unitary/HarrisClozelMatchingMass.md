# Matching stable sums by compact averaging

This is the measure and test construction for Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), (4.15) on p. 125 and Lemme 4.10 on p. 128.
It uses the `IsAssociated` convention of `HarrisClozelPadicNonvanishing`.
Put $G=\mathrm{GL}_n(E)$, $U=G^\theta$, $N(x)=x\theta(x)$ and
$T_k(x)=k^{-1}x\theta(k)$. Use compact open subgroups $K\subset G$ and
$L\subset U$ related by $l\in L\iff yly^{-1}\in K$ for $l\in U$.

## Comparing the measures

Fix a regular semisimple $\gamma\in U$, a unitary point $r$ conjugate in
$G$ to $\gamma$ and $s\in G$ with $y^{-1}N(s)y=r$. Suppose that within
the stable classes above $\gamma$, the two tests are supported on the
$L$-orbit of $r$ and the twisted $K$-orbit of $s$, respectively. By
exhaustiveness, the prescribed families of representatives contain a
representative of each relevant rational orbit. `match_mass` applies
`sum_mul_mass` to both sums with those representatives. Both stabilizer
masses equal the mass of the same subset of the centralizer of $\gamma$.
Indeed, transport on both sides can use conjugators taking the elements or
their norms to $N(s)$ by `transport_mass`. This uses commutativity of the
regular centralizer, and on the unitary side uses the relation between
$L$ and $K$. Cancel this nonzero common mass to deduce equality of stable
sums from equality of the two compact subgroup integrals.

## Constructing the unitary test

Let $W\subset U$ be compact open and invariant under conjugation by $L$.
Write $b(u)$ for characteristic coefficients. Suppose $s(b)$ is continuous
at $b(u)$ for each $u\in W$, with $y^{-1}N(s(b(u)))y$ conjugate to $u$
by $L$. For the given test $\varphi$ assume each $x$ with $\varphi(x)\ne0$
has norm conjugate to a point of $W$ and belongs to the twisted $K$-orbit
of $s(b(N(x)))$. Then `transfer` takes

$$
 f(u)=\frac{\mathbf{1}_W(u)}{\mu_U(L)}
 \int_K \varphi(T_k(s(b(u))))\,d\mu_G(k).
$$

The integral as a function of its argument $s$ is locally constant by
compactness of $K$ and local constancy of $\varphi$ (`compact_average`).
The section is continuous where needed, and $W$ is clopen and compact,
so $f$ is Schwartz–Bruhat.

On a stable class meeting $W$, the coefficients are constant and the
section supplies a norm representative. Invariance of $W$ keeps the entire
relevant $L$-orbit inside $W$. Hence the integral over $L$ cancels the
denominator, and `match_mass` applies. On every class missing $W$, both
sums vanish by the two support conditions. This also proves vanishing of
the unitary sum on classes that are not norms.

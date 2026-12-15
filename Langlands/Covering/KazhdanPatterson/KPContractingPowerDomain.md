# Polynomial roots and limiting signs on contracting translates

Let $F$ be a characteristic-zero nonarchimedean local field with a primitive $n$th root of unity, $n>0$, and $G=\mathrm{GL}_r(F)$ with $r>0$. The following internal result supplies local conditions for power transfer. `kpContractingPowerDomain` proves `KPContractingPowerDomainStatement`.

There is an identity neighborhood $U$ in $G$ with the following property. Let $z$ be a block scalar with distinct square values such that $(z^n)^j$ tends to an idempotent $e$ in the matrix algebra, with $z,z^{-1}\in F[e]$. Suppose $K\subseteq U$ is a compact subgroup centralizing $z$. Let $s\in G$ be semisimple for left multiplication and suppose $s^n$ is in the closure of the union of the conjugates of $Kz^n$ in the matrix algebra. Then

* $s^n$ admits an $n$th root in $F[s^n]$,
* if $n$ is even, the star sign is constant near $s$ on matrices with regular semisimple $n$th power.

Choose $U$ by intersecting the neighborhoods from `kpSmallPolynomialRoots` and, for even degree, `kpSmallPowerStarSign`, then restricting to units. Since $s^n$ remains semisimple, `kpCompactSemisimpleOrbit` gives one $x\in K$ with $s^n$ in the orbit closure of $xz^n$. By `kpContractingProjector` there is a conjugate $t$ of $s$ with $e\in F[t^n]$ and $t^nz^{-n}$ in the orbit closure of $x$. This brings the untranslated matrix into the two small domains.

Now `kpPolynomialRoots_translate` gives a polynomial root for $t^n$ and conjugation transports it to $s^n$. Both $z$ and $z^{-1}$ belong to $F[t^n]\subseteq F[t]$, so $(z^{-1}t)^n=t^nz^{-n}$. In even degree `kpBlockSquareStarSign` transfers the sign germ from $z^{-1}t$ to $t$, and conjugation gives the desired germ at $s$.

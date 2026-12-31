# Rational conjugacy classes meeting the unit

`StableJordanClassesStatement` isolates the group part of the stable
representative comparison and support calculation in J.-L. Waldspurger,
*L'endoscopie tordue n'est pas si tordue. Intégrales orbitales* (2006),
§5.4, pp. 61–62, before passing to Lie algebra coordinates.

Let $H$ be connected reductive over a characteristic zero nonarchimedean
local field $F$ in `Type`, with reductive model $M$. Write $K=M(\mathcal O_F)$
and $K^{nr}$ for the unramified integral subgroup in $H(F^{sep})$.
Take $\epsilon\in K^{nr}$ of order prime to the residue characteristic $p$
with central discrepancy $z_\sigma=\sigma(\epsilon)\epsilon^{-1}$.
Conjugation by $\epsilon$ is induced by an $F$-automorphism admitting a
neutral fixed group. For each presentation $i:D\to H$ of that connected
fixed group, $D$ is connected reductive and has a reductive model $N$
giving the intersections with $M$ over both $F$ and its maximal unramified
extension. Use one such $N$ for the following conclusions.

Write $L(a)=\epsilon i(a)$ and use $C$ for its restriction to $D(F)$,
viewing rational points as geometric points. Let $u\in D(F^{sep})$ be
Galois fixed with $i(u)$ topologically unipotent in $H(F^{sep})$. Assume
the full geometric centralizer of $L(u)$ lies in $i(D(F^{sep}))$.
This is the centralizer inclusion used in the strong regularity argument.
Let $S$ be the rational points of the geometric $D$-class of $u$. Let $T$
consist of the geometric $H$-conjugates $b$ of $L(u)$ in $K^{nr}$ with
$\sigma b=z_\sigma b$ for all $\sigma$.

* Every $v\in S$ is topologically unipotent. Its image $C(v)$ belongs to
  $T$ exactly when $v\in N(\mathcal O_F)$.
* Every $b\in T$ is $K$-conjugate to $C(v)$ for some integral $v\in S$.
* For $v,w\in S$ and $x\in H(F)$, the equality $x^{-1}C(v)x=C(w)$ holds
  exactly when $x=i(a)$ for some $a\in D(F)$ with $a^{-1}va=w$.
* If $v\in S$ and $x^{-1}C(v)x\in K^{nr}$ for $x\in H(F)$, then
  $x=i(a)k$ with $k\in K$ and $a^{-1}va\in N(\mathcal O_F)$.

The representative comparison follows from integrality of the conjugated
Jordan factors and the stable transporter correction of §5.3(iii).
The centralizer inclusion forces the rational conjugators between the
resulting representatives to come from $D(F)$, giving the support
factorization as well. The statement stops before logarithms and integration.

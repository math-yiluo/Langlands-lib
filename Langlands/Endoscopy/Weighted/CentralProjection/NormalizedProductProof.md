# Proof of the common local Haar factor

`normalizedProduct` chooses an open rectangle about zero in the domain
of the exponential of $T$. Intersect each side with the domain of the
corresponding chart for $Z$ or $S$. Their images are open neighborhoods
of the identity. Extend the latter neighborhood from $S$ to an open set
in $H$ by the subspace topology. Choose open subgroups $U\subset Z$
and $V\subset H$ inside these neighborhoods and the first congruence
subgroups. The inverse images of $U$ and $V\cap S$ within the chosen
sides are open neighborhoods $C,D$ of zero with the matching volumes.

Set $L=f(U\times V)$. The result `congruenceProduct` makes this a compact
open subgroup of measure $dz(U)dh(V)$. For $t\in T$, if
$a^{-1}ta=i(b)j(c)$ with $b\in U$ and $c\in V$, then
$a j(c)a^{-1}=(a i(b)a^{-1})^{-1}t$ belongs to $T$, so $c\in S$.
Using the exponential identity in both directions now gives
$$\{t\in T:a^{-1}ta\in L\}=\exp_T(C\times D).$$
The left side has volume $(dx\times dy)(C\times D)=dz(U)ds(V\cap S)$.
The factor $dz(U)$ is positive because $U$ is open and nonempty, and
finite because $U$ is closed in the compact first congruence subgroup.
Taking $i(U)$ for the central subset gives all the required data.

# Compact approximation preserving the value at one

The proof uses the cutoff estimates from `SchwartzCompactApproximation`.
Embed ${}^0G$ as a closed subset of the product of two copies of the
ambient algebra by pairing the linear realization of $g$ with its
inverse. Denote the resulting map by $p$. Compactness of the Cartan
length sublevel $\sigma\le n$ gives a nonzero scale $a_n$ for which
$\|a_n p(g)\|<1$ on that sublevel.

Take a smooth profile $F$ equal to zero inside the unit ball and one
outside the ball of radius two. Set $e_n(g)=F(a_n p(g))f(g)$ and
$g_n=f-e_n$. The profile product is smooth in exponential charts.
`decay_mixed` bounds each mixed seminorm of $e_n$ by a finite constant
times $(1+n)^{-1}$, using the product rule and higher weight estimates
for $f$. Thus $e_n$ belongs to the Schwartz space and tends to zero in
every mixed seminorm, including those with negative weight exponents.
The support of $g_n$ lies in the preimage of the closed ball of radius
two under the scaled closed embedding, so is compact.

For all sufficiently large $n$ one has $\sigma(1)\le n$. Then
$e_n(1)=0$, so $g_n(1)$ is eventually equal to $f(1)$. The proof uses
no connectedness assumption.

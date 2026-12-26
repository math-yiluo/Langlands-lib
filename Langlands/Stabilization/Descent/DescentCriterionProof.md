# Proof of membership in the selected set

`descentCriterion` proves `DescentCriterionStatement` using the calculation
of MW, vol. 2, VII.7.7, pp. 892–893. The common identity `fixed_ratio`
says that $s\theta(s)^{-1}=t\theta(t)^{-1}$ makes $s^{-1}t$ fixed.
It follows by multiplying on the left by $s^{-1}$ and on the right by
$\theta(t)$.

For the global assertion, `global_factor` uses that the action carries
$z$ into the centre. Consequently $z\sigma(z)^{-1}$ is central. Applying
`fixed_ratio` to (5) and commuting this central factor across
$\pi\delta(\sigma)$ makes $\pi\delta(\sigma)z\sigma(z)^{-1}$ fixed.
Write $\pi\delta(\sigma)=dc$ with $d\in Z(I)$ and $c\in Z(G)$. Cancelling
$d$ leaves $cz\sigma(z)^{-1}$ in $Z(G)^\theta$, hence in $Z(I)$. Expanding
the boundary of $z\pi(Y_{\rm sc})$ gives the required product of
$\pi\alpha(\sigma)$ and an element of $Z(I)$. Both factors lie in the
image of $I$, so $Y=z\pi(Y_{\rm sc})$ belongs to `D.Y`.

For `local_factor` let $s=bax^{-1}$, using the projected local factors.
Equation (8) gives $\xi=s^{-1}z\in T^\theta$, which admits a lift to the
smaller group by hypothesis. Centrality of $z$ and commutativity of $T$
give $z=\xi x^{-1}ba$ and $zx=\xi ba$. Substitution into $zmxkgh$ and
commutation of $a$ with $k$ give $(m\xi)(bk)((ag)h)$. This proves `meets`
by the allowed representative $bk$ and rational right factor $(ag)h$.

Multiplication by the local images of $j$ and $g'$ gives the claimed
decomposition of $jYg'$; the factor $t=(ag)hg'$ is rational because the
localization map is equivariant and $g'$ is rational. In `boundary_local`,
equivariance localizes the boundary, in which the rational right factor
$t$ cancels. Subgroup closure applied to the formula
for $\xi$ yields the integrality implication for $jm\xi$.

# Summing coefficients after restriction

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.4, printed pp. 192–193, (1)–(4), and II.1.5, pp. 194–196,
use the following finite regrouping. `IndivisibleSystem R J` means
$0\notin R$, $J\subseteq R$, and every root in $R$ is a positive
integer multiple of a unique member of $J$.

Let $R,J$ and $T,I$ be two such systems in the ambient Euclidean
space and its subspace $a$, respectively. Every nonzero projection
$p_a\beta$ of a root of $R$ is required to belong to $T$. For vectors
$\rho$ on $R$ and $c$ on $J$, set

$$
r(\delta)=\sum_{\beta\in R,\ p_a\beta=\delta}p_a\rho(\beta),
\qquad
r_0(\delta)=\sum_{\beta\in J,\ p_a\beta=\delta}p_a c(\beta).
$$

`RhoProjectionLaws` states that $r(\delta)$ lies on the line of
$\delta$ if each $\rho(\beta)$ lies on that of $\beta$. For $b\subseteq a$
and $0\ne\alpha\in b$, summing the projections to $b$ directly agrees
with summing $p_b r(\delta)$ over $\delta\in T$ projecting to $\alpha$.
This follows from $p_b p_a=p_b$. The restriction $\alpha\ne0$ permits
omission of the zero projection to $a$.

Finally, if $c(\beta)=\sum_{n\ge1,\ n\beta\in R}\rho(n\beta)$ for each
$\beta\in J$, then for each $\alpha\in I$,

$$
\sum_{n\ge1,\ n\alpha\in T}\bigl(r(n\alpha)-r_0(n\alpha)\bigr)=0.
$$

Indeed, if one positive multiple of $\beta$ projects to a positive
multiple of $\alpha$, uniqueness in the target partition forces
$p_a\beta$ to be a positive multiple of $\alpha$ as well. Grouping by
$\beta\in J$ now gives the identity. In II.1.5, $R$ consists of the
centralizer roots, $T$ of the restricted roots for the twisted Levi,
$\rho$ is the modified centralizer coefficient and
$c(\beta)=\rho^{\rm Art}(\beta,u)\check\beta$. The hypothesis on $c$
in that case is II.1.4(2).

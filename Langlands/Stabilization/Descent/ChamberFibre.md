# Counting normalized representatives

Let $p=(\mu,\omega)$ be normalized in the sense of
`ChamberParameters`. Write $W$ for the ambient Weyl group in the
coordinates, $W(\mu)$ for the Weyl group of the connected centralizer
and $\operatorname{Fib}(X)$ for the normalized pairs above the class
$X$ of $p$.

`ChamberFibreStatement` treats the transporter criterion of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.1 (4), p. 750, and the cardinality calculation in
VII.5.1 (4), pp. 813–814.

For another normalized pair $q=(\nu,\eta)$, `Intertwines w p q` means
$w\omega(\sigma)=\eta(\sigma)\sigma(w)$ for every $\sigma$. The two
pairs have equal classes exactly when some $w$ intertwines them and
sends $\mu$ to $\nu$. One may moreover require $w$ to send
$\Sigma^+(\mu)$ onto $\Sigma^+(\nu)$. The latter transporters are
called `Aligned`. The set `fix p` consists of the aligned transporters
from $p$ to itself, the group denoted by $\operatorname{Fix}$ on
p. 813. If $W(\mu)=W$ then this set consists of the identity alone.

Assume also that for each $w\in W$ the function
$\sigma\mapsto\sigma(w)$ is locally constant. This is the continuity
input for forming Weyl translates of pairs. Then the fibre is finite
and its cardinality satisfies

$$
|\operatorname{Fib}(X)|\,|W(\mu)|\,|\operatorname{Fix}(p)|=|W|.
$$

This product form applies to both counts in VII.5.1, using the
appropriate coordinates on each side.

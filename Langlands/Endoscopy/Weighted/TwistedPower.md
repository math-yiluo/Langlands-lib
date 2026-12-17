# A rational power in the twisted chart

`TwistedPowerStatement` isolates the algebraic step relating the chart of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.1, p. 122,
to the semidirect product of §4.2, p. 142. The statement works for affine
$G$ and any finite Galois extension $E/F$. The intended chart is defined
over a finite unramified extension.

Write $e:G(F)\to G_E(E)$ for `rationalExtend`. For a rational origin $o$
of the twisted space and a correction $t\in G_E(E)$, the point $go$ has
coordinate $e(g)t^{-1}$ at the new origin $to$. In the semidirect product
$G_E(E)\rtimes_\varphi C$ the definitions are

$$i(g)=(e(g),1),\qquad j(go)=(e(g)t^{-1},\theta).$$

`IsPinnedChart` records the algebraic properties used here from the choice
of pinning. The component $\theta$ acts on extended points by the twist at
$o$ followed by conjugation by $t$, and commutes with the Galois action.
There are specified positive integers $a,b$ prime to $p$ such that
$\theta^a=1$ and every $\sigma(t)t^{-1}$ is central with $b$-th power one.
Existence of a pinning and the two prime-to-$p$ conditions are separate
from this statement.

The two translations by rational points become multiplication by $i(g)$
on the corresponding sides. Each $j(\delta)$ has a positive prime-to-$p$
power in the image of $i$. More precisely, for each subgroup $J$ of
$G_E(E)$ stable under $\varphi(\theta)$ and containing both $t$ and $e(g)$,

$$j(go)^{ab}\in i(e^{-1}(J)).$$

The reason for this exponent is that taking the $a$-th power removes the
component. Each Galois conjugate of the resulting ordinary point differs
from it by a product of translates of central $b$-torsion. The $b$-th
power therefore descends. Stability keeps the ordinary coordinates in $J$
throughout the calculation. This gives the power condition of `TwistedJordan`
with $J$ equal to the whole group and permits the same test for an integral
subgroup or a Levi. The file gives the statement only.

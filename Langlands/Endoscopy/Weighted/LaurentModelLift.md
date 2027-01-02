# Model comparison along a Laurent expansion

Let $K\subseteq\Omega$ be fields, $F=K((t))$, and $L/F$ a valued extension.
Fix an $F$-algebra isomorphism $e:L\simeq\Omega((t))$ identifying the
valuation rings. Let $A$ be a domain with fraction field $E$ and let $d$ be
a `DiscSquare` identifying $A\to E$ with $\Omega[[t]]\to\Omega((t))$ on
spectra. The composite square $s$ of $d$ and `expansionSquare` then
compares $A\to E$ with $\mathcal O_L\to L$.

Take an integral model $M$ of $G/F$ over $\mathcal O_F$, a flat group
$H$ over $K[[t]]$, an identification $i:G\simeq H_F$, and a scheme map
$j:H\to M$ whose composite with `intoModel i` is the given generic map to
$M$. Suppose $U$ over $A$ has a morphism $p$ to $H$ over the disc projection
induced by $d$ and $K\to\Omega$. Then `laurentModel` gives a morphism from
$U$ to the model over $\mathcal O_L$ above the disc isomorphism of $s$.

The construction specializes `changedModel` of `ModelOverDisc`.
`expansion_over` checks compatibility on the puncture using that $e$ fixes
$F$, the scalar tower through $F$, and commutativity of $d$. The base disc
comparison for $K$ uses `seriesSquare`. For $g\in G(L)$, if an $E$-point
of $U$ projects by $p$ to `branchPoints` of $g$ along the puncture of $d$,
`laurentModel_point` identifies its image with `groupPoint` of $g$ along
the puncture of $s$. This follows from `changedModel_point` by the generic
point calculation `genericPoints_model` in `DiscGroupPoint`.

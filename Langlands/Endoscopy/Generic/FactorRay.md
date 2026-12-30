# Leading product on a square ray

`FactorRay` consists of finitely many fixed [root charts](RootProductDescent.md)
over a nonarchimedean local field $F$, with continuous structure maps,
fixed root types, dual norms, Lie coordinates $y_j$ and $a$-data.
There are also two [pairing charts](BifactorDescent.md) $I,J$ with
parameters in their domains depending on $t\in F$ and tending to the
marked points as $t\to 0$.

`Presents` compares this data with absolute pieces $P$ at $t\ne0$.
A bijection identifies the orbit sets preserving root type and dual
norm. After mapping each root field into the corresponding chart field,
its norm value is $z_j\exp(t^2 y_j)$ and its $a$-datum and character
agree with the chart data. The two pairing terms of $P$ are restrictions
of the indicated chart terms in the sense of `Bifactor.PairingRestriction`.
The orbit bijection and field embeddings may depend on the pieces and
the scale. No condition on either Lie quotient enters this definition.

In characteristic zero, let $t_l\in F^\times$ tend to zero. Choose any
neighborhoods at zero in the root charts and at the marked points in the
pairing charts. `FactorRayStatement` says that for all sufficiently large
$l$, **every** $P$ presented at $t_l$ has coordinates in these
neighborhoods. The leading arguments are nonzero. The product of their
characters times the two marked inverse pairings is the same value $L$
whether calculated in the orbit set of $P$ or on the fixed ray. Thus

$$P.\mathrm{reduced}(\epsilon,\omega)=\epsilon(\omega.\mathrm{character})L$$

for all the supplied local constants and Whittaker data. If the chart
fields are proper and both marked pairings lift as in `PairingChart.Liftable`,
then $|L|=1$. The condition `Unitary` names these sufficient hypotheses.

This internal consequence of [root descent](RootProductDescent.md) and
[pairing variation](BifactorDescent.md) is used to keep the signed
orbital weights fixed along a contraction. It does not assert that
pieces with a given presentation exist.

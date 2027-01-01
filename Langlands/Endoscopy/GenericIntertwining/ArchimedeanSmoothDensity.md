# Density in the smooth topology

Dense invariant subspaces of smooth vectors.

Let $H$ be a Hilbert representation of a linear real reductive group $G$,
let $V=H^\infty$ have the topology of the Hilbert norms of all word
derivatives, and let $D\subset V$ be a complex linear subspace stable
under $G$. If $D$ is dense in $H$, then it is dense in $V$.
`ClassicalForm.LeviSmooth.dense_of_invariant` proves this without
irreducibility or unitarity. `smoothAction` bundles the continuous
operators of the smooth representation for use in weak integrals.

This is a general lemma for the smooth realization of the Levi products
in AGIKMS (arXiv:2410.13504v3, §§1.7 and 2.5). The argument combines the
Gårding and compact averaging results used in `HarishChandraSpaceDense`
with the closed embedding and action of `HilbertSmoothTopology` and
`HilbertSmoothAction`.

## Proof

The word coordinates embed $V$ as a closed subspace of a product of copies
of $H$. This also gives completeness for the additive uniformity, so the
weak integrals used to form Gårding vectors and compact averages exist in
$V$. Write $T_{F,c}$ for Gårding smoothing by a test function $F$ on the
ambient algebra, followed by averaging over the maximal compact subgroup
with continuous weight $c$.

For each word $w$, the coordinate $d\pi(w)T_{F,c}z$ depends continuously
on the **Hilbert** vector underlying $z$. More precisely it is the
restriction of a continuous function on $H$. For the empty word this
follows by passing the inclusion $V\to H$ through both weak integrals and
using joint continuity with a common compact support. For the induction
step, `tendsto_compactAverage_gardingVector` and `tendsto_action` identify
$d\pi(X)T_{F,c}$ with a finite sum of operators of the same kind, with
differentiated tests and modified weights. Append $X$ on the right of
$w$ and apply the induction hypothesis term by term.

Both integrations preserve the closed invariant subspace
$\overline{D}^{\,V}$. Given $z\in V$, approximate its underlying Hilbert
vector by vectors from $D$. The coordinate result puts $T_{F,c}z$ in
$\overline{D}^{\,V}$ by `mem_closure_from_coordinates`. Finally
`mem_closure_compactAverage_isLeftFinite` removes the compact average,
and `mem_closure_gardingVector` removes the smoothing, both in $V$.

# Induced root data for stable subtraction

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 14.18 (pp. 127–128) and Definition 16.5
and Theorem 16.6 (pp. 151–152), uses two levels of induction. The
ordinary transfer sum runs over elliptic lifts of the given Levi
parameter. Each stable value in that sum is defined recursively using
the trivial datum of the endoscopic Levi. This module derives a root
datum existence statement from the need to realize both levels on the
same torus.

Fix `E : RootInduction ρ σ S M` with ordinary Levi roots $M$ and
endoscopic Levi roots $S$. `E.starts` is the image of the elliptic lifts
under the map to their root subsets. A node in `rootTower ρ S` is a
subset containing $S$. At a node $R$, `CorootSystem.tower` for
`originalSystem D ρ` takes the proper elliptic parameters modulo the
fixed centre of $R$, with finiteness supplied by `parameterTower`.
The child retains the roots of $R$ on whose coroots the parameter is
trivial. The recursion uses the fixed centre index at that child.

`E.Row` restricts the nodes to `E.starts` and all their descendants.
`StableTower.below` retains every proper parameter and its index.
`stable_below` proves equality with the original recursion on restricted
input functions by induction on the dimension, comparing corresponding
summands. The lemma `row_inter` proves $R\cap M=S$ on every row.
This holds at the starting nodes by `node_inter`, and passing to a
subset containing $S$ preserves it.

`InducedDiagramStatement E` asks, for finite acting group, for a choice
of `InducedDatum ρ R` at every reachable $R$. Each consists of a based
root datum $H$, an action $\eta$, a Levi $T$, and common coordinates.
An integral character lattice isomorphism identifies the roots bijectively
with $R$, preserves the pairings with the corresponding coroots and
intertwines $\eta$ with $\rho$. The Levi roots correspond exactly to
$S$. The included `ParameterRestriction` identifies the Levi Weyl actions
in both directions and gives the restriction on regular parameters.
`InducedDatum.frame` pulls back real cocharacters along the character
lattice isomorphism after rational scalar extension.

Given such a choice `A`, `E.diagram A` supplies the root data,
restrictions, recursion, entry map and indices of `StandardDiagram`.
The outer sum still uses the elliptic lifts themselves, so lifts with
the same entry retain their multiplicities. This module states the
existence of `A` and does not prove it or the local integral identity.

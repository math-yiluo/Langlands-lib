# Closed central translates of a regular orbit

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 39–41, (3.10)–(3.12′), evaluates distributions on Levi tests with
prescribed central character. To separate regular orbital integrals by
such tests one needs to control the central translation as well as the
ordinary conjugacy parameter. This module proves a topological fact used
for this purpose.

Fix a component $j$ over a finite set $V$ containing the infinite places.
Write $H$ for its central height subgroup and $W_V$ for the points of the
specified central torus. For $x\in H$, `centralOrbit` is the map

$$
W_V\times H_x\backslash H\longrightarrow H,\qquad
(z,H_xg)\longmapsto \iota_j(z)g^{-1}xg.
$$

Here $H_x$ is the ordinary centralizer in $H$. Assume that the point
represented by $x$ satisfies `RegularModTorus`.

* `center_closedEmbedding` follows by taking the finite product of the
  closed embeddings on local points of the torus.
* `centralOrbit_proper` bounds the preimage of a compact set $A$. For
  $y=\iota_j(z)g^{-1}xg\in A$, `height_bound` applied to $y$ and
  $z^{-1}$ puts $g^{-1}xg$ in a fixed compact set $B$ in the full component
  product. The ordinary orbit is closed and embedded, so this bounds
  $H_xg$ in a compact set. Also $\iota_j(z)\in AB^{-1}$, with $A$ viewed
  in the same product. The preimage is closed in the resulting compact
  rectangle.
* `centralOrbit_closedEmbedding` uses `StableShift.free_at` at every place
  to recover $z$ uniquely from the image. Cancelling this translation
  recovers the ordinary orbit parameter by `height_closedEmbedding`.
  Properness makes the continuous injection a closed map.
* `centralOrbit_range` identifies the image in the disjoint union of full
  components with `W.orbit (W.domain V) j x.val` by inverting the
  conjugator. The closed embeddings of the height subgroup and the
  component therefore give `centralOrbit_closed`.

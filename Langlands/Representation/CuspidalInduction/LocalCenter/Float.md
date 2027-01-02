# Floating along the filtration

Let $G$ be a topological group, $κ$ a field and `D` a geometry for $G$.
Throughout the floating construction assume `D.InvertibleLevels κ`, so
every compact open strict group $K(x,t)$ has invertible pro-order over $κ$.
Let `E` be a system at depth $b$ with finitely many selected simple
classes at each point. For $s\le b$, `System.float` sends each
selection at $x$ up the inclusion $K(x,b)\le K(x,s)$. The new cells must
lie in the old ones at each point. For $s<b$, `System.floatLT` obtains this
inclusion by adding $b$ to the cut list using `Geometry.refines`.
The construction uses the strict filtration `Geometry.K` throughout.

The proofs derive from `System.face` and `Sel.up_trans`. At a common
incidence the paths around the square of inclusions agree by transitivity
(`face_square`). Monotonicity then proves the new face inequality.
`Sel.Moves.up` transports equivariance, and `Sel.Finite.up` supplies
finiteness. Transitivity also gives `float_trans` on successively refined
cells, and `Sel.up_self` gives `float_self`. These identities hold for
entire selections. By `Sel.exists_up`, each selected simple at depth $b$ occurs in the
restriction of some selected simple at depth $s$. Conversely every selected
simple at depth $s$ has such a constituent by `Sel.up`. Thus
`support_float` preserves the set of points having a selected class.

`System.constant` identifies the selections within one cell using the two
face inequalities. Support passes to faces, is saturated and is stable
under the group. `face_stabilizes` uses `Geometry.nearby` at a point in
the closure, intersecting its neighborhood with the incident cell and
using constancy of its group. Equivariance then gives `invariant_face`.
In particular the larger group at a fixed point preserves the selection
there. Applying `Sel.act_up` gives `act_float` on every smooth object of
`S κ (D.K x s)`. It equates the action at depth $s$ on this object with
the action at depth $b$ on its restriction to $K(x,b)$.

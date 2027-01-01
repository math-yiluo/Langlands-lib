# Integral charts and centralizer translations on geometric branches

Let $X$ be a smooth curve over a finite field $k$, with local coordinates at
its closed points and cyclic enumerations of the embeddings of their residue
fields into $\bar k$. Fix a commutative group scheme $H$ over $X$ with orbit
coordinates $T$. These coordinates identify each local acting group $J_x$
with loops of $H$ in the coefficient ring of the chosen branch model.
For a group scheme $M$ over $X$, `OrbitCoordinates.Ambient` gives the analogous
identification of the local ambient group $G_x$ with loops of $M$. It must
identify integral subgroups. A morphism $H_x\to M_x$ over each original disc
must induce the given homomorphism $J_x\to G_x$ in these coordinates.

Assume $X$ is separated over $k$ and $X_{\bar k}$ is integral with Noetherian
underlying space. On the family at $\bar k$ over the geometric curve, fix
an identification $e$ of the pulled back ambient model with the family of a
group scheme $U$ on $X_{\bar k}$. For each branch $b=(x,i)$, `loops` composes
the ambient coordinates with `branchLoops` for $e$, including the change of
coefficient embedding for $i$. Both maps identify integral subgroups, giving
`loops_integral`.

Take an action of $U$ on $V$ with invariant $\chi:V\to C$, a parameter, a
Higgs pair in that fibre and integral frames $q$ at the geometric closed
points. Given an open $W$ of $V$ and local coset tests, `Tests` requires
that each test on the coset of $g\in G_x$ agree with `IntegralOrbit` for the
reference field in the frame at $b$, evaluated on the corresponding loop.
Under this hypothesis `chartAt` gives the closed disc chart, transporting
along the equality identifying its point with the point of $b$. The inverse
of `branchPoint` selects these charts in `charts`, and `index` records that
the selection recovers each point.

Finally fix a commutative group scheme over $C$ with stabilizer evaluation
$E$, and an identification $c$ of the pulled back $H$ with the centralizer
at the parameter. `Intertwines` requires that the two branch model
isomorphisms for $e,c$ carry the base change of the original disc morphism
to the centralizer morphism evaluated in the chosen frame. Applying the loop
chart to translation by a centralizer section expresses it by composition
with this last morphism. Naturality in `branchLoops_map` and the ambient
embedding equation give `translate_chartAt`. Extensionality then gives the
homomorphism equality `translation_eq`, which specializes at the selected
branch to `embeddingAt_eq`. This supplies the embedding comparison used in
`matches_actingPrincipal`.

# Geometric distributions in a real K-space

The first paragraph of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.5.7 (p. 134), describes the real distribution space
for a stable semisimple class by its summands on the K-space components.
`KOrbital.geomOver` allows any set $O$ in the disjoint union. `atClass` takes
$O$ to consist of semisimple elements geometrically conjugate across the
K-space to the chosen representative using the transport maps of I.1.11.

`geometric` requires finite rational orbit support of a continuous linear
form on the invariant quotient. `geomOver` also imposes support on `locus O`.
On component $i$ this locus consists of points with a commuting decomposition
whose semisimple part belongs to $O_i$, the preimage of $O$ along the component
inclusion. These are support conditions on the original smooth tests.

`mem_geometric` and `mem_over` apply the finite family duality and support
lemmas to the tagged rational orbits. In particular `mem_over` identifies
the condition on each restriction with `ArchIntegrals.sourceOver` for $O_i$.
The linear equivalence `split` restricts this duality to the indicated
subspaces. Its inverse reassembles the underlying component forms and uses
`mem_over` to check support. The product is a finite direct sum. `sum_split`
gives its evaluation formula, `split_zero_of_empty` treats components where
$O_i$ is empty, and `over_empty` gives the zero space for empty $O$.

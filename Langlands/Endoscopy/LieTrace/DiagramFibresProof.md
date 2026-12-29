# Finiteness for the diagram relation

`diagramFibres` applies the two geometric lemmas `OrdinaryFibres.forward`
and `OrdinaryFibres.reverse` to the full fibres of the relation defined by
existence of a diagram. The lemmas work over a characteristic zero
nonarchimedean local field and its algebraic closure in any common
universe. For \(A=\{x\mid\text{Nonempty}(C.\mathrm{Diagram}\ y\ x)\}\),
membership itself supplies the hypothesis of `forward`. The analogous
set with \(x\) fixed gives the hypothesis of `reverse`. The diagrams
supply regular charts at both ends. Thus both lemmas apply directly
under the row membership and regularity restrictions in
`DiagramFibresStatement`.

For fixed \(y\) the chosen pinned coordinates of \(y\) vary in a finite
Weyl orbit. Equal coordinates give stably conjugate images by the inner
twist comparison. For fixed \(x\) the intermediate points on the
quasi-split form are stably conjugate, and the finite Weyl orbit of their
coordinates controls the possible stable classes on the endoscopic side.
In each case `stableReps` and selection from the actual fibre give a finite
rational transversal. Neither `CarriesRoots` nor a choice of a transfer
factor is needed.

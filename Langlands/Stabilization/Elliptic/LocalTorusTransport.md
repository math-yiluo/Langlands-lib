# Local torus pairings in the coordinates of the global torus

`LocalTorusComparison.transport` converts a character isomorphism for the base change $T_L$ to one from `LocalTorusH1 F L T` to the characters of `LocalComponents F T (decompositionMonoidHom L j)`. Here $F$ is a number field, $L$ an extension, and $j$ an $F$-embedding of their algebraic closures. These are the two coordinate systems in [adelic and local compatibility](AdelicTorusLocalCompatibility.md) and [the local cup pairing](../../Endoscopy/LocalDuality/TorusCup.md).

The construction is derived from the universal property of base change and equivariant transport on lattices.

* `pointEquiv` uses `Lie.affineBaseChangeEquiv` in the direction from points on $T$ to points on $T_L$. Naturality in the test algebra proves equivariance, and naturality in the target proves compatibility with homomorphisms of tori. `classEquiv` applies this isomorphism and its inverse to locally constant cocycles. `classEquiv_map` expresses naturality even when two representatives are supplied separately.
* `chart` extends cocharacters along $j$ and compares the direct base change with the tower through $L$. The torus splits over the algebraic closure of $F$, so extension is bijective. `towerExtension_galois` gives equivariance for compatible automorphisms, and `galoisRepresentation_scalarExtension` identifies the action after changing ground field. Naturality of the tower isomorphism gives `chart_map` and hence the dual pullback formula.
* `pushFixed` precomposes characters by the inverse lattice comparison. Both it and its inverse are continuous by `continuous_fixedDualPullback`, since each evaluation coordinate pulls back to another evaluation coordinate. They identify the identity components and hence give `pushComponents` on the quotients.

`transport` composes the class comparison, the given local isomorphism and precomposition with `pushComponents`. `transport_family` proves naturality on all tori and supplies the trivial homomorphism for other commutative group schemes. The auxiliary `transpose` uses finite abelian double duality over $\mathbb C$ to reverse the order of the arguments of a perfect pairing.

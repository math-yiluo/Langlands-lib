# Commutation of lifts of positive torus points

`PositiveTorusLiftCommutationStatement` concerns a homomorphism from a split torus to \(G\). If its entire intrinsic positive real subgroup maps into the centralizer of \(g\in G(\mathbb A)\), every lift of a point in that image commutes with every lift of \(g\).

The proof `positiveTorusLiftCommutation` conjugates the continuous homomorphic lift of the positive subgroup by a lift of \(g\). The image under the covering map is the original homomorphism, hence uniqueness of `positiveRealTorusLift` identifies the conjugate lift with the original one. Any other point lift differs by an element of the central kernel, which also commutes with the lift of \(g\). This allows the positive split-component translations used in the Eisenstein difference equations to commute with lifted Levi translations when the split component centralizes the Levi.

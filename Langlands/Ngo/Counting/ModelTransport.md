# Transport of an orbital model

`Langlands.Ngo.Counting.ModelTransportStatement` is an internal comparison for Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §1.7, p. 16 and proof of Proposition 8.2.5, pp. 145–146. One presentation of the rational group can come from Galois fixed points and the other from Frobenius fixed points in the loop group.

Suppose the topological group isomorphism `e` from `F` to `G` identifies the stabilizers `H` of `x` and `J` of `y`, and the subgroups `K` and `L` used to test integrality. For every `a` the condition `a⁻¹ • x ∈ U` agrees with `(e a)⁻¹ • y ∈ V`. The actions can be on different spaces.

There is a homeomorphism `q` from `H ∖ F` to `J ∖ G` sending the class of `a` to that of `e a`. For Borel structures on both quotients and measures `dg` on `F` and `ν` on `H ∖ F`, the `IsOrbitalModel` condition is equivalent to the corresponding condition using `e` and `q` to push forward `dg` and `ν`. This holds for every group action on the point set of the twisted groupoid, its two automorphisms and each twist. The volume factor `c` is unchanged.

Two quotient spaces enter the comparison. The measure `ν` belongs to the stabilizer quotient. The identification of the fixed twist in the model instead uses the cosets `aK`, with the integral test above. Transport must respect the action of the stabilizer on these cosets as well as the normalization of the measure.

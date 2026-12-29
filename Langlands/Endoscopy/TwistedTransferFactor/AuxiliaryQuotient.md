# The relative quotient of the two pullbacks and its differential

`AuxiliaryQuotientStatement` takes two `AuxiliaryTorus` data for the same twist, derived cover and z-extension in characteristic zero. Forgetting the two auxiliary coordinates induces a surjective Galois-equivariant map from the pullback quotient to the original torus quotient. The products of the two `oneSub` maps and of the two `diff` maps each determine a unique `StableQuotient.Differential` with the prescribed representative map. Composing the latter induced map with the forgetful map gives the original differential on the quotient of the preimage tori.

`AuxiliaryTorus.pair` uses the geometric points of the two pullbacks. Its subgroup consists of pairs with opposite central coordinates both in $G$ and in $H_1$. Thus the central relation in the original tori and the central relation in the auxiliary coordinates are imposed simultaneously. The homomorphism `forget` uses the two projections to the original tori. Only the latter relation in $H_1$ is dropped on passing to the target.

This models the lift from $S$ to $S_1$ and the differential $U\to S_1$ in KS §4.4 on geometric points. The statement concerns this explicit quotient. It does not identify its character lattice with the lattice description of $S_1$ or assert exactness at the middle term for arbitrary norms.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–38 for the central relation and pp. 42–43 for the pullback quotient and lifting of the differential.

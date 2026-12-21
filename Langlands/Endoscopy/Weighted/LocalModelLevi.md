# Constructing the rational Levi inside the ambient group

`LocalModel.of_ambient` derives the existential conclusion of
`LocalModelStatement` from the quasi-split ambient group, a smooth model
with connected reductive special fibre, a compatible pinning with maximal
rational torus, the integral torus data, the Weyl-order hypothesis and
`LeviDirections`. The proof uses the following consequences of the two
invariant directions.

1. `exists_direction` realizes the two functionals $z,y$ by rational
   cocharacters of the ambient torus. Let $\lambda$ be the cocharacter for
   $z$. The ambient root indices orthogonal to $\lambda$ correspond exactly
   to $S$ under the given root identification. On those indices the
   cocharacter for $y$ is regular.
2. `Dynamic.rationalParabolicModel` gives a rational parabolic and its
   rational Levi $M$, whose image in $G$ represents the centralizer of
   $\lambda$. The ambient torus factors through $M$ and stays maximal
   there. The integral torus therefore supplies all rational parabolic
   charts by `LocalParabolics.nonempty_of_integralTorus`.
3. Base change to the separable closure preserves the centralizer
   description. By `dynamicCentralizerRoots` the geometric roots of $M$
   are the roots orthogonal to $\lambda$. The theorem
   `IsRootDatumOf.orthogonalRootPairing` identifies a root datum with
   exactly these indices and the original character and cocharacter
   lattices, pairing, roots and coroots restricted accordingly.
4. Apply `quasiSplit_of_direction` and `regularPinning` to $M$ using $y$.
   Its simple vectors obey the ordinary Galois permutation law. The two
   tori coincide, so the Levi has the original action on characters and
   the lattice compatibility uses the identity torus isomorphism.
5. Both Weyl-order conditions follow from `LeviCoordinates.weyl_isUnit`.
   The resulting `LocalLevi` has the original integral torus. The theorem
   `LocalLevi.exists_integral` normalizes the vectors in both pinnings
   and supplies the claimed integral data.

The chamber on $M$ is determined by the second direction. The construction
requires no dominance of the first direction for the original ambient base.

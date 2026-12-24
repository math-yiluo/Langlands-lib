# The binary homomorphism attached to a Kostant pair

Let $p$ be a split pinning, $a$ a simple root and $r$ a system of Kostant root maps. `KostantRootMaps.binary` constructs a homomorphism from $\mathrm{SL}_2(k)$ to the rational points of the group over an infinite field $k$. Its upper and lower unipotent coordinates are the actual maps $r_a^+$ and $r_a^-$, and its diagonal is the coroot of $a$ composed with the inclusion of the torus.

The construction uses `BigCellRelations.lift` from `SpecialLinearBinaryPresentation`. Following the calculation of `LinkedRootSpecialLinearHom`, `binaryRelations` verifies those relations directly for the maps supplied by `KostantRootMaps`. The additive laws are `fieldRootPoint_add`. Torus equivariance and the root–coroot pairing two give conjugation by the coroot at $u$ through the scalars $u^2$ and $u^{-2}$. For $u=1+tb$ invertible, the relation
$$
  r_a^+(t)r_a^-(b)=r_a^-(u^{-1}b)\,a^\vee(u)\,r_a^+(u^{-1}t)
$$
is the specialization of `r.relation` at the base point, using the identification of $k$ with its global functions. Infinitude supplies a field element outside each specified pair as required by the lifting theorem. Entrywise computations identify the upper, lower and diagonal matrices with those of the presentation, so the three values follow from its evaluation lemmas.

For a test pinning of a local Levi datum, `simpleHom` transports this homomorphism over the separable closure to geometric points by `GeometricLie.overField`. The diagonal formula is preserved. When the local datum is integral and two is nonzero, `TestPinning.integralDirections` from `IntegralRootParameters` now proves that both unipotent coordinates of this homomorphism act by automorphisms of the geometric Lie lattice at all integral parameters.

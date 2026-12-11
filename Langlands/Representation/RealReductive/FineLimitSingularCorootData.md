# Singular coroot data of fine limits of discrete series

A compact root of a compact Cartan is imaginary. The half-turn in its compact root plane gives a representative of the reflection in the identity component. The definition `compactRootReflectionInFullGroup` takes the image of such a representative in the full group.

On a compact Cartan of the zero Levi, an unrealized reflection must therefore come from a noncompact root. Normalize its root plane and apply the real descent criterion of `ParabolicLeviCartanReflectionDescent`. Conversely, `ReflectionLatticeObstruction` excludes a representative of a reflection with a lattice obstruction. This proves `hasReflectionLatticeObstruction_iff_not_isRealizedReflection` for every root of the compact Cartan under the connected-real-points hypothesis on the ambient group.

The equivalence `isFineLimit_iff_nondegenerateLimit_and_singularCorootData` keeps the closed invariant subspace, Cartan, parameter and positive system of the fine limit. It converts the reflection condition of fineness to the singular coroot computation of Shelstad (1983), §3.7, (3.7.5), at those same data.

# The automorphic split-place bound from the local split-algebra bound

`divisionMemberGammaSplitLevel_of_local` proves
`DivisionMemberGammaSplitLevelReductionStatement` in the namespace
`Langlands.Automorphic.DivisionHeckeClass`.

Fix a split finite place `w`. The proof uses `CompletionPadic.padicField w` and
`CompletionPadic.topologicalData w` for the p-adic structure of `E_w`.
The dimension and central simplicity of `B = E_w ⊗[E] A` follow from base change of the
central simple algebra `A`. The continuous chart in
`FiniteAlgebraUnits.affinePointsContinuousEquiv` has underlying group equivalence
`placeUnitChart w`, so it identifies coefficients on the local points with functions on `Bˣ`.

For an irreducible closed invariant summand `T`, `exists_finite_factor`, applied with
`finitePlaceFactorOccurrence`, supplies an irreducible admissible representation `ρ` of
`G'(E_w)` and a nonzero equivariant linear map `j` into `T`.
`injective_of_isIrreducible` makes `j` injective. For a vector `v` with `z = j(v) ≠ 0`, an open
subgroup fixing `v` also fixes `z`. Because the local action preserves the inner product, this
subgroup fixes the functional `x ↦ ⟪z, j(x)⟫` for the dual action. The matrix coefficient of
`v` and this functional, transported to `Bˣ`, is the restriction of `placeCoefficient hG' w z z`.
Its value at the identity is `⟪z, z⟫ ≠ 0`, and it vanishes off the units by definition.

The proof restricts the functional equation of `IsMemberGammaFactor` to the singleton of
this member coefficient, retaining the supplied additive Haar measure and gamma factor.
The local proposition gives the lower bound. For the upper-bound clause, the preimage of
the common local open subgroup under the continuous chart is open, and the image under
`j` of the nonzero local fixed vector furnishes the required vector in the summand.

The reduction uses the local bound stated in `SplitSimpleAlgebraGammaLevelStatement`.
The occurrence and coefficient arguments are derived from the cited Library declarations.

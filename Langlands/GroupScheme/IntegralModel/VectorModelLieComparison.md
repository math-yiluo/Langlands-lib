# Lie lattices of smooth models of vector groups

Lean module: `Langlands.GroupScheme.IntegralModel.VectorModelLieComparison`.

Let `U` be a group over a field `K` with natural vector coordinates `e`
(`RelativeRoot.IsNaturalVectorCoordinates e`), so that `U ≅ 𝔾_a^n` compatibly with all test
schemes. Let `M` be a smooth model of `U` over a domain `R` with fraction field `K`, and let
`(A, L)` extend `(R, K)` with `A ∩ K = R`. Assume moreover that over `A`, homomorphisms of
generic fibres preserving integral points extend to homomorphisms of smooth models
(`HasSmoothHomExtension` over `A`). The main result computes `Lie(M)` from the integral points
of `M ⊗_R A`: if these are the points whose coordinates lie in `B · Aⁿ` for an invertible matrix
`B`, then `Lie(M)` is the set of tangent vectors whose Lie coordinates are the coordinates of a
point of `M(R)`. This is the Lie-algebra computation of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §C.2.2 and §C.5.4, for models of vector groups
(compare Remark C.5.5); the formulation and proof are internal.

## Rational coordinates

Namespace `RelativeRoot`:

- `rationalCoordinateVector e g : Fin n → K`: the coordinates of a rational point `g` of `U`;
  `exists_rationalCoordinateVector_eq` (every vector is attained) and
  `rationalCoordinateVector_injective`.
- `rationalCoordinateVector_rationalExtend`: in the base-changed coordinates
  `vectorBaseChangeCoordinates e L`, the coordinates of the extension of `g` to `L` are the
  images of those of `g`.
- `vectorLieCoordinates_baseChangeMap`: the Lie coordinates of the base change of a tangent
  vector in the base-changed coordinates are the images of its Lie coordinates.

## The coordinate-lattice model

Namespace `IntegralModel`:

- `retarget_isSmooth`: retargeting keeps smoothness.
- `coordinateLatticeModel he B`: the matrix vector model `matrixVector A L n B`, retargeted to
  `W` along the inverse of the coordinate isomorphism `vectorGroupIso e he`. Its integral points
  are the points with coordinates in `B · Aⁿ` (`coordinateLatticeModel_mem_integralPoints`), it
  is smooth (`coordinateLatticeModel_isSmooth`), and its Lie lattice consists of the tangent
  vectors with Lie coordinates in `B · Aⁿ` (`coordinateLatticeModel_mem_lieLattice`, from
  `lieLattice_retarget` and `matrixVector_mem_lieLattice_iff`).

## The comparison

`mem_lieLattice_iff_rationalCoordinateVector A L he hintersection hext M hM B hB X`, with
`hext : HasSmoothHomExtension` over `A` and
`hB : ∀ g, g ∈ (M.baseChange A L).integralPoints ↔ ∃ c, rationalCoordinateVector (vectorBaseChangeCoordinates e L) g = B *ᵥ (algebraMap A L ∘ c)`:
`X ∈ M.lieLattice ↔ ∃ g ∈ M.integralPoints, vectorLieCoordinates e he (CommAlgCat.of K K) X = rationalCoordinateVector e g`.

Proof. By `hB`, `M ⊗_R A` and the coordinate-lattice model have the same integral points, so they
have the same Lie lattice (`lieLattice_eq_of_integralPoints_eq`, using `hext` and smoothness of
`M ⊗_R A`). Let `g` be the rational point with coordinates the Lie coordinates of `X`. Then
`X ∈ Lie(M)` iff its base change lies in `Lie(M ⊗_R A)` (`baseChangeMap_mem_lieLattice` and the
descent `mem_lieLattice_of_baseChangeMap_mem_of_range_iff`) iff its Lie coordinates over `L` lie
in `B · Aⁿ` iff the extension of `g` lies in `(M ⊗_R A)(A)` iff `g ∈ M(R)`
(`mem_integralPoints_rationalExtend_iff`). Injectivity of the coordinates gives the stated form.

## Lattices in `Kⁿ`

`exists_matrix_of_isLattice`: for a principal ideal domain `R` with fraction field `K`, a lattice
`Λ ⊆ Kⁿ` (`Submodule.IsLattice K Λ`) is `B · Rⁿ` for an invertible matrix `B`: `Λ` is free of
rank `n`, and `B` is the matrix of a basis of `Λ`, which is a basis of `Kⁿ`
(`Module.Basis.extendOfIsLattice`).

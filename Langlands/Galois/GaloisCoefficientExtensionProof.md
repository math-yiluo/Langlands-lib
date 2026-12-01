# Extension of the coefficients of a continuous Galois representation

Module `Langlands.Galois.GaloisCoefficientExtensionProof`, namespace
`Langlands.GaloisRepresentation`. It proves `GaloisCoefficientExtensionStatement` of
[`HarrisMiddleDegreeNormalizationStatement`](HarrisMiddleDegreeNormalizationStatement.md)
at its published universe parameters and with no added hypothesis.

```lean
theorem galoisCoefficientExtension :
    GaloisCoefficientExtensionStatement.{uK, uL, uM, uV, uW}
```

The statement, as published: for a number field `K`, topological fields `L` and `M` and a
continuous ring homomorphism `f : L → M`, every `A : Objects K L` (carrier in the universe
`uV`) has some `B : Objects K M` (carrier in the universe `max uM uW`) of the same
dimension such that at every finite place `v` of `K`, whenever `A` has Euler polynomial
`P` at `v` (`HasEulerPolynomialAt A v P`), `B` has Euler polynomial `f(P)` at `v`.

## Construction

Let `d = dim_L A` and let `b` be the basis `Module.finBasis L A` reindexed by
`ULift (Fin d)` (`coefficientBasis`); the index type `coefficientIndex A` lies in the
universe `uW`.

- `GaloisCoefficientExtension.endHom f b : End_L(V) →+* End_M(n → M)` sends an
  endomorphism `φ` to the `M`-linear map whose matrix is `f` applied entrywise to the matrix
  of `φ` in `b` (`endHom_apply`). It is the composite of the ring isomorphism
  `LinearMap.toMatrixAlgEquiv b`, the entrywise map `f.mapMatrix` and `Matrix.toLinAlgEquiv'`,
  so it is a ring homomorphism.
- `GaloisCoefficientExtension.endSemilinear` is the same map as an `f`-semilinear map.
- `GaloisCoefficientExtension.charpoly_endHom`: the characteristic polynomial of
  `endHom f b φ` is `f` applied to that of `φ` (`Matrix.charpoly_toLin'`,
  `Matrix.charpoly_map`, `LinearMap.charpoly_toMatrix`).

`extendCoefficients f hf A : Objects K M` is the representation `g ↦ endHom f b (A(g))` on
`coefficientIndex A → M`, whose carrier lies in the universe `max uM uW`. Up to
isomorphism it is `M ⊗_{L,f} A` with `g` acting by `1 ⊗ A(g)`: `M^d` with the matrices
`f(Mat_b(A(g)))` is that representation written in the basis `1 ⊗ b`. The module works with
the matrix model directly and does not use the purely algebraic
`Langlands.FiniteRepresentation.extendCoefficients` of
`Langlands.Weil.Representation.CoefficientExtension`.

Continuity. Give `End_L(A)` and `End_M(M^d)` their module topologies. The continuity of `A`
in `Objects` is continuity of `g ↦ A(g)` for the module topology on `End_L(A)`, and the
continuity required of the extension is the same for `End_M(M^d)`. The map
`endSemilinear` is `f`-semilinear with `f` continuous, from a finite-dimensional space with
its module topology to a space with a module topology (which is a topological module by
`ModuleTopology.continuousAdd` and `ModuleTopology.continuousSMul`), so it is continuous by
`IsModuleTopology.continuous_of_linearMapₛₗ`; compose with the continuity of `A`.

## Properties and proof

- `extendCoefficients_representation`: the action of `g` is `endHom f b (A(g))`, by
  definition.
- `rank_extendCoefficients`: the dimension of `coefficientIndex A → M` is the cardinality
  of `ULift (Fin d)`, that is `d`.
- `isUnramifiedAt_extendCoefficients`: if `A(i) = 1` for every `i` in the inertia group at
  `v`, then `endHom f b (A(i)) = endHom f b 1 = 1`.
- `eulerPolynomial_extendCoefficients`: for every `g` in the local Galois group at `v`, the
  Euler polynomial of the localization of `extendCoefficients f hf A` at `g` is `f` applied
  to that of `A`. The Euler polynomial is the reversed characteristic polynomial; the
  characteristic polynomial maps by `charpoly_endHom`, and reversal commutes with `f`
  because `f` is injective (a ring homomorphism out of a field), so it preserves the degree
  (`natDegree_map_eq_of_injective`, `reflect_map`).

`galoisCoefficientExtension` takes `B = extendCoefficients f hf A`. Given
`HasEulerPolynomialAt A v P`, that is `A` unramified at `v` and a lift `g` of geometric
Frobenius at `v` with Euler polynomial `P`, the same lift `g` witnesses
`HasEulerPolynomialAt B v (f(P))` by the last two items.

Lean reports that `galoisCoefficientExtension` depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only.

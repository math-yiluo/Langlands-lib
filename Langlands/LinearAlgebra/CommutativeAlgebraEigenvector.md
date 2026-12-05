# Common eigenvectors of commutative algebras

The module `Langlands.LinearAlgebra.CommutativeAlgebraEigenvector` (namespace
`Langlands.LinearAlgebra`) proves that a commutative algebra acting on a nonzero
finite-dimensional vector space over an algebraically closed field of characteristic zero has
a common eigenvector, whose eigenvalues form an algebra character.

## Statement

`exists_algHom_eigenvector Ω A V hcomm`: let `Ω` be an algebraically closed field of
characteristic zero, `A` a ring with an `Ω`-algebra structure whose multiplication commutes
(`hcomm : ∀ a b : A, a * b = b * a`), and `V` a nonzero (`Nontrivial V`) finite-dimensional
`Ω`-vector space with an `A`-module structure compatible with the `Ω`-structure
(`IsScalarTower Ω A V`). Then there are an `Ω`-algebra homomorphism `ω : A →ₐ[Ω] Ω` and a
vector `v ≠ 0` in `V` with `a • v = ω a • v` for every `a : A`.

Commutativity is a hypothesis rather than a `CommRing` instance, so that the theorem applies
to rings whose commutativity is a theorem about a particular instance, such as the Hecke
algebras `LevelHeckeAlgebra R c.level` of the chart levels (`unramifiedChartHeckeCommutative`,
module `Langlands.Shimura.Unitary.UnramifiedChartHeckeProof`).

## Proof

With the commutator bracket, `A` is a Lie algebra over `Ω` and `V` a Lie module
(Mathlib's `LieRing.ofAssociativeRing`, `LieAlgebra.ofAssociativeAlgebra`,
`LieRingModule.ofAssociativeModule`, `LieModule.ofAssociativeModule`). The bracket vanishes by
`hcomm`, so `A` is abelian, hence solvable. Lie's theorem in Mathlib
(`LieModule.exists_nontrivial_weightSpace_of_isSolvable`, which uses that `Ω` is algebraically
closed of characteristic zero and `V` finite-dimensional) gives a weight `χ : A → Ω` with a
nonzero weight space, and a nonzero `v` in it, so `a • v = χ(a) • v` for every `a`. The weight
is linear; it is multiplicative and unital, and it extends the algebra map from `Ω`, because
`v ≠ 0` and `c ↦ c • v` is injective: for example `χ(a b) • v = (a b) • v =
a • (χ(b) • v) = χ(a) χ(b) • v`. So `χ` is an `Ω`-algebra homomorphism.

This is the standard fact that commuting operators on a finite-dimensional space over an
algebraically closed field have a common eigenvector; the characteristic-zero hypothesis comes
from the Mathlib form of Lie's theorem used.

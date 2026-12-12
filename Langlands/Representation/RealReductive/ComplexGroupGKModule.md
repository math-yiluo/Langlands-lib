# The `(𝔤𝔩_n(ℂ), U(n))`-module of a unitary representation of `GL_n(ℂ)`

Module: `Langlands.Representation.RealReductive.ComplexGroupGKModule`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

`P : ComplexGroupRepresentation n` is a unitary irreducible representation of
`GL_n(ℂ) = (Unit → M_n(ℂ))ˣ` on a Hilbert space, with an action `P.lie` of
`𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (`HarrisUnitaryLieAlgebra n Bool`) on its `U(n)`-finite vectors
`complexFinite n P.action`. This module puts these vectors in the Library's framework of
`(𝔤𝔩_n(ℂ), U(n))`-modules (`IsComplexGKModule`).

## Definitions

* `complexMatrixGroup n`: `GL_n(ℂ)` as a `RealReductiveGroup` on the real algebra
  `Unit → M_n(ℂ)`. `toUnits` is the identity, the involution is the placewise conjugate
  transpose `piConjTranspose n Unit`, there are no equations and the hull is everything. It agrees
  with `compactInvolution n` (`complexMatrixGroup_dagger`).
* `pairEquiv`, `lieEquiv`: the isomorphism `ℂ ⊗_ℝ 𝔤𝔩_n(ℂ) ≃ 𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` with
  `z ⊗ X ↦ z • (X, X̄)` (`lieEquiv_tmul`). It is the Library's `ComplexGenericLarge.tensorLieEquiv`
  followed by the reindexing of the factors `0, 1` as `false, true`.
* `unitaryUnit k`: a unitary matrix as a point of `GL_n(ℂ)`. `toCompact` is the same map with
  values in the compact unitary group `(compactInvolution n).unitary`, and it is surjective
  (`toCompact_surjective`).
* `kRep P k = P(unitaryUnit k)` on the `U(n)`-finite vectors, and
  `gkLie P = P.lie ∘ lieEquiv`, so that `gkLie P (z ⊗ X) = z • P.lie (X, X̄)` (`gkLie_tmul`).

## Results

* `exists_clm_eqOn`: let `F` be a subspace of a normed space `H` and `T` a finite-dimensional
  subspace of `F`. A linear form on `F` agrees on `T` with a continuous linear form on `H`. This
  is Hahn–Banach, `exists_extension_norm_eq`.
* `mem_of_hasDerivAt`, `hasDerivAt_linear`, `continuous_linear`: let a curve lie in a
  finite-dimensional subspace and be differentiable (resp. continuous) in `H`. Then its
  derivative lies in the subspace, and every linear form applied to it is differentiable (resp.
  continuous).
* `isComplexTangent_conj`, `exists_isComplexTangent`: conjugating a tangent curve by `g`
  conjugates its tangent vector. Every `X` is tangent to the one-parameter group `exp(tX)`
  (`UnitaryEulerPoincare.isComplexTangent_expG`).
* `isComplexGKModule`: `(kRep P, gkLie P)` satisfies `IsComplexGKModule`.
* `inner_lie_complexification`: `P.lie (X, X̄)` is skew-Hermitian for the inner product of `P`.

## Proof of `isComplexGKModule`

* Every vector is finite: the orbit spans for `kRep P` and for the compact unitary group
  coincide, because `toCompact` is surjective. The vectors of `complexFinite` are finite for the
  restricted representation (`FiniteVectors.isFiniteVector_map_iff`).
* Continuity of `k ↦ ℓ(kRep P k v)`: the action of `P` is jointly continuous, the orbit lies in
  the finite-dimensional orbit span, and `continuous_linear` applies.
* Derivative: a curve `γ` in `U(n)` with `γ(0) = 1` and entrywise derivative `X` gives a tangent
  curve `unitaryUnit ∘ γ`. Then `P.differentiates` and `hasDerivAt_linear` apply.
* Covariance `kRep P k ∘ gkLie P (1 ⊗ X) = gkLie P (1 ⊗ k X k*) ∘ kRep P k`: differentiate
  `t ↦ P(k) P(c(t)) v = P(k c(t) k⁻¹) P(k) v` along a tangent curve `c` of `X`, and use the
  uniqueness of derivatives.
* Skewness: differentiate the constant `⟪P(c(t)) v, P(c(t)) w⟫ = ⟪v, w⟫` (`HasDerivAt.inner`).

## Provenance

The `(𝔤, K)`-module of a unitary representation on its `K`-finite vectors is standard; see A. W.
Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter VIII, Proposition 8.5,
printed p. 208, for smoothness of admissible `K`-finite vectors. This module derives the
conditions of `IsComplexGKModule` directly from the axioms of `ComplexGroupRepresentation`.

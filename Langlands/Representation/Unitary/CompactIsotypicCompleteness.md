# Completeness of isotypic projections on a compact group

The module proves that a continuous function on a compact group is zero when all
its isotypic projections vanish. On the way it builds the right regular
representation on `L²` and the matrix coefficients of a finite-dimensional
invariant subspace.

## Right regular representation

For a right-invariant measure `ν` on a topological group `K`,
`compactRightTranslateL2 ν k` is the linear isometry `φ ↦ φ(· k)` of
`Lp ℂ 2 ν`, given by Mathlib's composition with a measure-preserving map.
`compactRightRegular ν` assembles these into a `Representation ℂ K (Lp ℂ 2 ν)`.
The identity `(φ(· h))(· g) = φ(· gh)` holds almost everywhere, and Lean checks it
through the a.e. composition lemma for quasi-measure-preserving maps.
`norm_compactRightRegular_apply` and `inner_compactRightRegular` say that the
action preserves norms and inner products.

`continuous_compactRightRegular_apply` proves strong continuity, `k ↦ φ(· k)`, when
`K` is R₁ and `ν` is locally finite and inner regular for sets of finite measure.
This is Mathlib's continuity of composition in `Lp` along a continuous family of
measure-preserving maps, applied to the curried map `(k, y) ↦ y k`.

## Matrix coefficients of an invariant subspace

Let `ρ` act on a complex inner product space `E`, and let `P` be a subspace
stable under every `ρ(k)`. `Langlands.Automorphic.PlaceComponent.restrictRep ρ P hPi` gives the
restricted representation on `P` using Mathlib's `Subrepresentation.toRepresentation`.

Suppose `P` is finite-dimensional, and let `b` be `stdOrthonormalBasis ℂ P`.
`coefficientMatrix ρ hPi` is the monoid homomorphism
`k ↦ (⟪b a, ρ(k) b c⟫)_{a,c}`. It is the restriction followed by Mathlib's star
algebra equivalence `LinearMap.toMatrixOrthonormal b`, so multiplicativity comes
for free. The module proves four facts about it:

- `restrictRep_apply_eq_sum` expands `ρ(k) b c` as `∑ a, τ(k)_{a c} • b a`, the
  orthonormal expansion.
- `continuous_coefficientMatrix`: the matrix is continuous whenever every orbit
  map `k ↦ ρ(k) x` is.
- `coefficientMatrix_mem_unitaryGroup`: the matrices are unitary when `ρ`
  preserves inner products. The entries of `τ(k)⋆ τ(k)` are
  `∑ e ⟪ρ(k) b a, b e⟫ ⟪b e, ρ(k) b c⟫ = ⟪ρ(k) b a, ρ(k) b c⟫ = ⟪b a, b c⟫`, by
  Parseval's identity in `P`.
- `coefficientMatrix_irreducible`: if `P` has no closed invariant subspaces
  besides `⊥` and `P`, then `τ` has no invariant subspaces of `Fin n → ℂ` besides
  `⊥` and `⊤`. Pull an invariant `W` back to `P` along the coordinate isomorphism
  `b.toBasis.equivFun`. Its image in `E` is finite-dimensional, so closed, and it
  is invariant because the coordinates of `ρ(k) x` are `τ(k)` times those of `x`
  (`equivFun_restrictRep_apply`). The two possible images correspond to `W = ⊥`
  and `W = ⊤`.

## Right invariance on compact groups

`isMulRightInvariant_of_isProbabilityMeasure` proves that a left-invariant,
open-positive probability measure on a compact group is right-invariant. Such a
measure is a Haar measure. The right translate `map (· * g) μ` is again
left-invariant and finite, so Mathlib's uniqueness of Haar measure on compact
groups gives `map (· * g) μ = c • μ`. Evaluating at the whole space gives
`c = 1`. The Library lemma `Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace`
reaches the same conclusion for Haar measures on Hausdorff compact groups; this
version assumes no separation axiom.

## Completeness

`eq_zero_of_forall_integral_isotypicWeight_mul_eq_zero`: let `K` be a compact
topological group with its Borel structure, and let `ν` be a left-invariant,
open-positive probability measure. Let `f : K → ℂ` be continuous, and suppose that

`∫ d · conj (tr τ(k)) · f(x k) dν(k) = 0`

for every point `x` and every continuous irreducible unitary matrix representation
`τ` of every dimension `d`. Here irreducible means that the only subspaces of
`Fin d → ℂ` stable under all `τ(k)` are `⊥` and `⊤`, and the weight is
`Langlands.Archimedean.isotypicWeight τ`. Then `f = 0`.

The proof in Lean:

1. `ν` is right-invariant by the lemma above. Let `F` be the class of `f` in
   `L²(K, ν)`. Then `ρ(k) F` is the class of the continuous function
   `Ψ k = f(· k)`, where `Ψ : C(K, C(K, ℂ))` is the curried map.
2. `exists_orthogonal_irreducible_family_of_compact`, applied to `ρ =
   compactRightRegular ν`, gives pairwise orthogonal finite-dimensional
   irreducible closed invariant subspaces `P` whose sum is dense. It suffices to
   show that every basis vector `b c` of every such `P` is orthogonal to `F`.
3. Let `τ = coefficientMatrix ρ` on `P`. By the previous section it is a
   continuous irreducible unitary matrix representation. Unitarity of `ρ` and
   `τ(k⁻¹) = τ(k)⋆` give `⟪b c, ρ(k) F⟫ = ⟪ρ(k⁻¹) b c, F⟫ = ∑ a τ(k)_{c a} ⟪b a, F⟫`.
   The orthogonality relation `Langlands.Archimedean.integral_isotypicWeight_mul_apply`
   then gives `∫ ι(k) ⟪b c, ρ(k) F⟫ dν = ⟪b c, F⟫`, where `ι` is the isotypic weight.
4. The same integral is `⟪b c, toLp (∫ ι(k) • Ψ k dν)⟫`. The interchange uses the
   Bochner integral in the Banach space `C(K, ℂ)` of the continuous function
   `k ↦ ι(k) • Ψ k`, the continuous linear map `ContinuousMap.toLp`, and
   `integral_inner`. Evaluation at `y` is a continuous linear map on `C(K, ℂ)`, so
   `(∫ ι(k) • Ψ k dν)(y) = ∫ ι(k) f(y k) dν = 0` by the hypothesis. Hence
   `⟪b c, F⟫ = 0`.
5. So the dense sum, and hence its closure `⊤`, lies in `(ℂ ∙ F)ᗮ`. Therefore
   `F = 0`, and `f = 0` because `ContinuousMap.toLp` is injective for an
   open-positive measure.

## Sources

The decomposition in step 2 is the compact unitary decomposition of A. W. Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 1.12(d), printed
p. 17, as formalized in `CompactUnitaryHilbertBasis` (source ID
`knapp-1986-representation-theory-semisimple-groups`). The completeness statement
is the standard consequence of the Peter–Weyl theorem: a continuous function on a
compact group is determined by its isotypic components under right translation.
The proof above derives it from that decomposition and the Schur orthogonality
relation in `CompactIsotypicProjection`. It does not use density of matrix
coefficients in `C(K)`.

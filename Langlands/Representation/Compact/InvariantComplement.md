# Invariant complements for representations of compact groups

Module `Langlands.Representation.Compact.InvariantComplement`.

A finite-dimensional representation of a compact group is completely reducible: every
invariant subspace has an invariant complement. This is the classical analogue of Maschke's
theorem for compact groups, proved here with Weyl's unitarian trick: an invariant inner
product turns the orthogonal complement of an invariant subspace into an invariant
complement.

## Statements

- `inner_toEuclideanLin_of_mem_unitaryGroup`: a unitary matrix `M` (an element of
  `Matrix.unitaryGroup m ℂ`) preserves the inner product of `EuclideanSpace ℂ m`:
  `⟨M x, M y⟩ = ⟨x, y⟩`.
- `exists_isCompl_invariant`: let `K` be a compact topological group and `σ_K` a
  representation of `K` on a finite-dimensional complex vector space `E` whose matrix
  coefficients `k ↦ ℓ(σ_K(k) e)` are continuous for every `e ∈ E` and every linear functional
  `ℓ`. Then every `σ_K(K)`-stable subspace `U` of `E` has a `σ_K(K)`-stable complement `C`
  (`IsCompl U C`).

Continuity is only assumed for the matrix coefficients: no topology on `E` is used.

## Proofs

**Unitary matrices.** `⟨M x, M y⟩ = ⟨M* M x, y⟩` by the adjoint of `toEuclideanLin M`, which
is `toEuclideanLin` of the conjugate transpose, and `M* M = 1` for a unitary `M`.

**Complete reducibility.** Fix a basis `b` of `E` with `m = dim E` elements and let
`τ(k) ∈ Mat_m(ℂ)` be the matrix of `σ_K(k)` in `b`. Its entries are the matrix coefficients
`b*_i(σ_K(k) b_j)`, so `τ : K → GL_m(ℂ)` is a continuous homomorphism. The Library's
`compactMatrixUnitarization` (averaging an inner product over the Haar measure of `K`) gives
an invertible matrix `B` such that `B τ(k) B⁻¹` is unitary for every `k`.

Let `Φ : E → ℂ^m` be the linear isomorphism `e ↦ B · (coordinates of e in b)`, with values in
`EuclideanSpace ℂ (Fin m)`. Then `Φ(σ_K(k) e) = (B τ(k) B⁻¹) Φ(e)`: in the coordinates given by
`Φ` every `σ_K(k)` acts by a unitary matrix. Put `U' = Φ(U)` and
`C = Φ⁻¹(U'^⊥)`, the preimage of the orthogonal complement of `U'`.

- `C` is `K`-stable: for `e ∈ C`, `u ∈ U` and `k ∈ K`,
  `⟨Φ(u), Φ(σ_K(k) e)⟩ = ⟨(Bτ(k)B⁻¹) Φ(σ_K(k⁻¹) u), (Bτ(k)B⁻¹) Φ(e)⟩ = ⟨Φ(σ_K(k⁻¹) u), Φ(e)⟩`,
  which vanishes because `σ_K(k⁻¹) u ∈ U` and `Φ(e) ∈ U'^⊥`.
- `U` and `C` are complements: `U'` and `U'^⊥` are complements in the finite-dimensional
  inner product space (`Submodule.isCompl_orthogonal`), and pulling back along the linear
  isomorphism `Φ` preserves complements; the pullback of `U' = Φ(U)` is `U` since `Φ` is
  injective.

# The `GL₂` of an adjacent pair of coordinates at a fixed factor

Let `C` be a similitude model with antidiagonal form over `S`, and let `w = w̄` be a fixed
index, so that `B_w` is an unramified quadratic extension with conjugation `c`
(`C.unitary.fixedConj w`). Let `p, q` be adjacent coordinates, `q = p + 1`, with `q < q̄`,
where `ī` is the reversed coordinate. The four coordinates `p < q < q̄ < p̄` are then distinct.
This module builds the homomorphism `Φ : GL₂(B_w) → G` through which the Weyl element
`(p q)(q̄ p̄)` at `w` and its root group are computed in the module
`PrincipalSeriesInertStep`.

## The conjugation of a fixed factor

Namespace `UnramifiedUnitaryDatum`.

* `fixedConj_fixedConj`: the conjugation `c` of `B_w` at a fixed index is an involution.
* `fixedConj_continuous`: `c` is continuous.
* `fixedConj_mem_integer`: `c` preserves the valuation ring of `B_w`.

## The unitary condition at a fixed index

Namespace `SimilitudeModel`.

* `form_eq_weylLong`: the antidiagonal form at every index is the permutation matrix
  `weylLong n` of the reversal of coordinates.
* `fixedTwist_apply`: at a fixed index the twist of the factor is
  `revTwist c : X ↦ J c(X)⁻ᵀ J⁻¹` (module `PrincipalSeriesRevTwist`), so the `w`-component of
  a unitary element is a fixed point of `revTwist c`.

## The block `Ψ`

* `inertLeft hpq`, `inertRight hpq : Fin 2 ↪ Fin n`: the coordinates `(p, q)` and the mirrored
  coordinates `(q̄, p̄)`. `inertRight_rev`, `inertLeft_rev`: each is the mirror of the other,
  `inertRight(ā) = (inertLeft a)‾` and conversely. `inert_disjoint`: under `q < q̄` their
  ranges are disjoint. `inertRight_strictMono`: `inertRight` is increasing.
* `inertBlock w hpq hq = Ψ : GL₂(B_w) →* GL_n(B_w)`,
  `Ψ(A) = ι_{p,q}(A) · ι_{q̄,p̄}(revTwist c A)` (`inertBlock_apply`). It is multiplicative
  because block embeddings at disjoint coordinates commute (`blockEmbed_commute`).
* `revTwist_inertBlock`: `Ψ(A)` is fixed by `revTwist c`, by `revTwist_blockEmbed` and the
  involutivity of `revTwist c`.
* `inertBlock_apply_left`: the rows `p` and `q` of `Ψ(A)` are those of `ι_{p,q}(A)`.
* `inertBlock_mem_upperUnipotent`, `inertBlock_mem_lowerUnipotent`, `inertBlock_isDiag`,
  `inertBlock_mem_integralMatrices`: `Ψ` maps upper (lower) unipotent, diagonal, and integral
  matrices with integral inverse to matrices of the same kind: each block is of that kind by
  the corresponding property of `revTwist c`, both block embeddings are increasing
  (`inertRight_strictMono` for the mirrored one), `fixedConj_mem_integer` gives integrality,
  and for diagonality the rows of the product are read off by
  `blockEmbed_mul_blockEmbed_apply`.
* `continuous_inertBlock`: `Ψ` is continuous.

## The homomorphism `Φ`

With a linear order on `W`:

* `inertEmbedding w hpq hq = Φ : GL₂(B_w) →* C.G`: the unitary element of multiplier `1` whose
  `w`-component is `Ψ(A)` and whose other components are `1` (`toPi_inertEmbedding`,
  `toPi_inertEmbedding_self`, `toPi_inertEmbedding_of_ne`); it is twist-fixed
  (`twistPi_toPi_inertEmbedding`).
* `inertEmbedding_mem_N`, `inertEmbedding_mem_oppositeRadical`, `inertEmbedding_mem_T`,
  `inertEmbedding_mem_K`: `Φ` maps upper (lower) unipotent, diagonal and integral matrices with
  integral inverse into `C.N`, `C.oppositeRadical`, `C.T` and `C.K`, by the component criteria
  of the module `PrincipalSeriesUnitaryComponents`.
* `inertCoordinate_inertEmbedding`: the entry `(p, q)` of the `w`-component of `Φ(A)` is the
  upper right entry `A₀₁`.
* `continuous_inertEmbedding`: `Φ` is continuous (criterion `continuous_of_twistPi`).

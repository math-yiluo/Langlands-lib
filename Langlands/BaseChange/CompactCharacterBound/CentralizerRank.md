# The rank of the centralizer of a semisimple unit

Let `A` be a finite-dimensional algebra over a field `F`. Let `α` be an algebra automorphism of
`A`. `adjointFixedAlgebra α` is the subalgebra `A^α` of `α`-fixed elements. For
`X ∈ A`, `adjointEndomorphism F X` is `ad X : Y ↦ XY - YX`. `lieAlgebraRank F A` is the rank
`ℓ` of `A` as a Lie algebra under the commutator. `adjointEta F X` is Harish-Chandra's `η(X)`,
the coefficient of `t^ℓ` in `det(t - ad X)`. All four are definitions in the Library modules
`Langlands.BaseChange.TwistedCharacter.SemisimpleSlice` and
`Langlands.HarmonicAnalysis.UnitConjugation.RegularSet`.

## Statements

- `exists_ne_zero_det_add_smul_ne_zero`: over an infinite field, take endomorphisms `a` and `b`
  of a finite-dimensional space with `det a ≠ 0`. Then `det(a + t b) ≠ 0` for some `t ≠ 0`.
  In a basis, `t ↦ det(a + t b)` is a polynomial with constant term `det a ≠ 0`. A nonzero
  polynomial has finitely many roots, so `t` can avoid them and `0`.
- `isCompl_adjointFixedAlgebra_range`: if `α` is semisimple as a linear map, then
  `A = A^α ⊕ (1 - α) A`. Semisimplicity gives an `α`-invariant complement `q` of `A^α`.
  `1 - α` is injective on `q`, hence bijective on `q`, so `q ⊆ (1 - α) A`. Conversely,
  `(1 - α) A = (1 - α) q` because `1 - α` kills `A^α`.
- `adjointEndomorphism_mapsTo_fixed`: for `X ∈ A^α`, `ad X` maps `A^α` and `(1 - α) A` into
  themselves. This holds because `ad X` commutes with `α`.
- `lieAlgebraRank_le_natTrailingDegree_charpoly_fixed`: let `α` be conjugation by a unit `s`,
  `α X = s X s⁻¹`, and assume `α` semisimple and `F` infinite. Then for every `Z ∈ A^α` the
  multiplicity of the root `0` of `det(t - ad Z)` on `A^α` is at least `ℓ = rank A`.
- `lieAlgebraRank_le_lieAlgebraRank_fixed`: under the same hypotheses, `rank A ≤ rank A^α`.
  Apply the previous statement at a regular element of `A^α` (`regularSet_nonempty`,
  `mem_regularSet_iff`).
- `charpoly_coeff_fixed_eq_adjointEta_or_eq_zero`: under the same hypotheses, the coefficient
  of `t^(rank A)` in `det(t - ad Z)` on `A^α` is either `η_{A^α}(Z)` or `0`. When the two ranks
  agree it is `η_{A^α}(Z)` by definition. When `rank A < rank A^α` it lies below the trailing
  degree, because the trailing degree is at least `rank A^α` by `lieAlgebraRank_le`.

## Proof of the rank inequality

The element `s` lies in `A^α` and commutes with every element of `A^α`. Since `α` is
conjugation by `s`, `ad s` vanishes on `A^α`. `ad s` is injective on the complement
`q = (1 - α) A`: an element of its kernel is fixed by `α`, so it lies in `A^α ∩ q = 0`. Let
`a` and `b` be the restrictions of `ad s` and `ad Z` to `q`. Choose `t ≠ 0` with
`det(a + t b) ≠ 0`, and put `X = t⁻¹ s + Z ∈ A^α`. Then `ad X` acts on `A^α` as `ad Z`, and on
`q` as `t⁻¹ (a + t b)`, which is invertible. By `charpoly_eq_mul_restrict`,
`det(t - ad X)` on `A` is `det(t - ad Z)` on `A^α` times a polynomial with nonzero constant
term. The two polynomials therefore have the same trailing degree. That trailing degree is at
least `rank A` by `lieAlgebraRank_le`.

Adding the central element `t⁻¹ s` of `A^α` leaves the action on `A^α` unchanged. For a
suitable `t`, it makes the action on `q` invertible.

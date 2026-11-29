# Trace-one elements and Frobenius-fixed elements of connected rings

`Langlands/RingTheory/ConnectedGaloisTrace.lean`, namespace `Langlands.ConnectedRing`.

Two elementary facts about a commutative ring `B` whose only idempotents are `0` and `1`. They
are the ring-theoretic inputs of the Artin–Schreier descent of
`Langlands/Cohomology/ArtinSchreierCochainDescent.lean` (its hypotheses `htrace` and `hfix`),
applied to the rings of functions of the connected finite étale Galois covers of a connected
affine scheme. The file imports only Mathlib.

## Declarations

- `twistedMul R g : B ⊗[R] B →ₐ[R] B`, the multiplication twisted by `g`, sending `x ⊗ y` to
  `x * g • y` (`twistedMul_tmul`); for `g = 1` it is the multiplication map
  `Algebra.TensorProduct.lmul'` (`twistedMul_one_apply`).
- `exists_sum_smul_eq_one`: let `B` be a formally unramified `R`-algebra of essentially finite
  type with no idempotents other than `0` and `1`, and let a finite group `G` act faithfully on
  `B` by `R`-algebra automorphisms (`MulSemiringAction G B`, `SMulCommClass G R B`, and every `g`
  fixing all of `B` is `1`). Then some `t : B` has `∑ g, g • t = 1`.
- `prod_sub_castHom`: in a ring of prime characteristic `p`,
  `∏ a : ZMod p, (x - a) = x ^ p - x`.
- `exists_castHom_eq_of_pow_eq_self`: in a ring of prime characteristic `p` with no idempotents
  other than `0` and `1`, every `b` with `b ^ p = b` is the image of some `a : ZMod p`.

## Proofs

`exists_sum_smul_eq_one`. This is the existence of an element of trace one for a Galois
extension of commutative rings in the sense of Chase, Harrison and Rosenberg (*Galois theory and
Galois cohomology of commutative rings*, Mem. Amer. Math. Soc. 52, 1965); the proof here goes
through the diagonal idempotent. Since `B` is formally unramified of essentially finite type,
`Algebra.FormallyUnramified.iff_exists_tensorProduct` gives `e : B ⊗[R] B` with
`e * (b ⊗ 1 - 1 ⊗ b) = 0` for all `b` and `lmul' e = 1`. Then
`e * u = e * (lmul' u ⊗ 1)` for every `u`, so `e` is idempotent, and so is each
`s g = twistedMul R g e`. Applying `twistedMul R g` to `e * (b ⊗ 1 - 1 ⊗ b) = 0` gives
`(g • b - b) * s g = 0`. As `B` is connected, `s g` is `0` or `1`; if `s g = 1` then `g` fixes
`B`, so `g = 1` by faithfulness, while `s 1 = lmul' e = 1`. Hence `∑ g, s g = 1`. Writing
`e = ∑ x_k ⊗ y_k` (`TensorProduct.exists_finset`), this says `∑ x_k * T y_k = 1`, where
`T y = ∑ g, g • y` takes values in the fixed subalgebra `A = FixedPoints.subalgebra R B G`.
The image `I ⊆ A` of `T` is an ideal of `A` whose extension to `B` contains `1`. Since `B` is
integral over `A` (`Algebra.IsInvariant.isIntegral`), an ideal of `A` whose extension is the
unit ideal is the unit ideal (`Ideal.map_eq_top_iff`), so `1 ∈ I`, that is, `T t = 1` for some
`t`.

`prod_sub_castHom`. The polynomial `X ^ p - X` over `ZMod p` is monic and has all of `ZMod p`
as its roots (`FiniteField.roots_X_pow_card_sub_X`), so it is `∏ a, (X - C a)`
(`Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq`); evaluate at `x` along
`ZMod.castHom`.

`exists_castHom_eq_of_pow_eq_self`. Write `p = m + 2`. For each `a`, `c = b - a` satisfies
`c ^ p = c` (Frobenius is additive and fixes the prime field), so `c ^ (m + 1)` is idempotent,
hence `0` or `1`. If it were `1` for every `a`, the product over `a` of the `c ^ (m + 1)` would
be `1`; but it is `(b ^ p - b) ^ (m + 1) = 0` by `prod_sub_castHom`, a contradiction in the
nonzero ring `B`. So `(b - a) ^ (m + 1) = 0` for some `a`, and then
`b - a = (b - a) ^ p = (b - a) * (b - a) ^ (m + 1) = 0`.

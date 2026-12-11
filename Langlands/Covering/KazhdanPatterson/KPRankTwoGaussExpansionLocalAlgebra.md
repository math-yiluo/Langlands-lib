# Unipotent, Weyl and torus elements in a central cover of `GL₂`

This module works with an arbitrary central extension `τ.Extension` of `GL₂(F)` over a field `F`, by a commutative group `A` whose elements satisfy `a ^ n = 1`, where `n` is invertible in `F`. It is the group-theoretic part of the evaluation of the local integrals in Lemma II.3.4 of Kazhdan–Patterson. Everything is in the namespace `Langlands.KazhdanPatterson.KPRankTwoGaussExpansion`.

## Canonical lifts

- `upperTrans` and `lowerTrans` are the upper and lower unipotent transvections as homomorphisms from `Multiplicative F`.
- `hom_ext_of_projection`: two homomorphisms from an `n`-divisible group into the extension that have the same projections coincide. Their quotient takes values in `A`, which is killed by `n`.
- `powerLiftHom` is the `n`-th power of the set-theoretic section along the `n`-th part of a homomorphism to the base. It is a homomorphic lift (`projection_powerLiftHom`). This gives the canonical lifts `upperHom` and `lowerHom` of the two unipotent subgroups. By `eq_upperHom`, every homomorphic lift of the upper unipotent subgroup is `upperHom`.
- `lowerLift` conjugates a lift of the upper unipotent subgroup by a lift `w₀` of the Weyl element. `lowerLift_eq_lowerHom` identifies it with the canonical lower lift.

## Weyl words and the diagonal

- `weylWord τ n a` is the word `u(a) ū(-a⁻¹) u(a)` in the canonical unipotent lifts. It lies over the matrix `[[0, a], [-a⁻¹, 0]]` (`coe_projection_weylWord`). `projection_coroot` shows that the Library's coroot lift `kpLocalCorootLift τ n _ a`, the word `W(a) W(-1)`, lies over `diag(a, a⁻¹)`.
- `diagLift τ n c` is the lift `W(-c) W(1)` of `diag(c, c⁻¹)` (`projection_diagLift`).
- `weyl_mul_upper` is the Bruhat decomposition `w₀ u(z) = u(z⁻¹) (W(-z⁻¹) w₀) ū(z⁻¹)` for `z ≠ 0`. `projection_weyl_sq` and `weyl_sq_commute` show that the square of a Weyl lift is central.
- `conj_upper`, `conj_lower` and `conj_weylWord`: conjugation by an element over `diag(t₀, t₁)` rescales the parameter of the unipotent lifts and of the Weyl words by `t₀ / t₁`. `commute_of_pow_lift`: two elements `a` and `b` of the extension commute when `a` lies over the image of `a₁ ^ n` for some `a₁` whose image commutes with that of `b`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

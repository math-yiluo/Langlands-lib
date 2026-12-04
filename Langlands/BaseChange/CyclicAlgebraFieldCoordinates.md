# Coordinates of a cyclic algebra through a given field quotient

Let `F` be a field and `E` a commutative `F`-algebra that is cyclic with generator `σ` of
order `l` (`IsCyclicAlgebra σ l`: `E` is finite and reduced over `F` of dimension `l`, `σ` has
order `l`, and the elements fixed by `σ` are the scalars). Let `ι : E →ₐ[F] L` be a
surjective homomorphism onto a field `L`. The module builds coordinates of `E` with values
in this given field `L`, with the zeroth coordinate equal to `ι`.

## Statements

- `IsKernelPeriod σ ι g`: `ι ∘ σ^g` and `ι` have the same kernel. The degree `l` is a kernel
  period (`isKernelPeriod_degree`), and kernel periods are closed under addition.
  `kernelPeriod hσ ι` is the least positive kernel period `N`.
- `cyclicCoordinateHom ι N : E →ₐ[F] (Fin N → L)`, `x ↦ (ι (σ^i x))_{i < N}`.
- `cyclicCoordinateHom_injective` and `cyclicCoordinateHom_surjective` (the latter for
  surjective `ι`) for `N = kernelPeriod hσ ι`. `cyclicCoordinateEquiv hσ hι` is the
  resulting isomorphism `E ≃ₐ[F] (Fin N → L)`, with
  `cyclicCoordinateEquiv_apply : c x i = ι (σ^i x)`.
- `kernelPeriodAut hσ hι : L ≃ₐ[F] L` is the automorphism `τ` with
  `τ (ι x) = ι (σ^N x)` (`kernelPeriodAut_apply`).
- `cyclicCoordinateEquiv_shift`: `c (σ x) i = c x (i + 1)` for `i + 1 < N`;
  `cyclicCoordinateEquiv_wrap`: `c (σ x) (N - 1) = τ (c x 0)`.
- `kernelPeriod_mul_finrank`: `N · [L : F] = l`.
- `isCyclicAlgebra_kernelPeriodAut`: `L` is a cyclic `F`-algebra with generator `τ` of order
  `[L : F]`.
- `exists_cyclicCoordinates` packages these facts with `N = m + 1`: there are `m`, `d`, an
  isomorphism `c : E ≃ₐ[F] (Fin (m + 1) → L)` with `c x i = ι (σ^i x)`, and `τ` with
  `IsCyclicAlgebra τ d` and `(m + 1) d = l`. Here `σ` shifts the coordinates and acts by `τ`
  at the wrap. These are the hypotheses on the coordinates in
  `CyclicProductSphericalReductionStatement`.

## Proofs

*Kernel period.* `l` is a kernel period because `σ^l = 1`. So the least positive one exists
(`Nat.find`).

*Injectivity.* Let `I` be the kernel of `c`. By minimality of `N`, `ι ∘ σ^N` and `ι` have
the same kernel, so `I` is stable under `σ` (`cyclicCoordinateHom_eq_zero_of_eq_zero`). The
algebra `E` is finite over a field, so artinian, and reduced, so semisimple. Hence
`I = (e)` for an idempotent `e` (`IsSemisimpleRing.ideal_eq_span_idempotent`). From
`σ e ∈ (e)` and `e = σ (σ^{l-1} e) ∈ (σ e)`, one gets `σ e · e = σ e` and `e · σ e = e`,
so `σ e = e`. Then `e` is a scalar `t` with `t² = t`, so `t = 0` or `t = 1`. The case
`t = 1` is impossible because the zeroth coordinate of `c 1` is `ι 1 = 1`. So `I = 0`.

*Surjectivity.* The kernels of `ι ∘ σ^i` for `i < N` are maximal ideals, since `ι ∘ σ^i` is
surjective onto a field. They are pairwise distinct: equal kernels for `i < j < N` would
make `j - i` a kernel period smaller than `N` (`ker_pow_ne`). Distinct maximal ideals are
pairwise coprime, so the Chinese remainder theorem
(`Ideal.quotientInfToPiQuotient_surj`) gives an element with prescribed values.

*The automorphism `τ`.* `ι ∘ σ^N` kills the kernel of `ι`, so it factors through
`E ⧸ ker ι ≅ L`. The resulting endomorphism of `L` is injective because `L` is a field and
surjective because `ι` and `σ^N` are.

*Degree and cyclicity.* Comparing dimensions through `c` gives `l = N · [L : F]`. Then
`τ^{[L:F]}` acts on `ι x` as `σ^{N [L:F]} = σ^l = 1`, so the order of `τ` divides `[L : F]`.
Conversely `τ^k = 1` gives `σ^{N k} = 1` on all coordinates, so `l = N [L : F]` divides
`N k`, and `[L : F]` divides `k`. If `τ y = y`, the constant vector `(y, …, y)` is
`c z` for some `z` with `σ z = z` (shift and wrap), so `z` is a scalar `t` and `y = ι t`
is a scalar.

## Relation to other Library results

`exists_cyclicAlgebraFieldCoordinates` (`Langlands/BaseChange/CyclicProductConcordance.lean`)
gives coordinates in a residue field `E ⧸ 𝔪` for some maximal ideal.
`exists_cyclicProductFieldCoordinates` (`Langlands/BaseChange/CyclicProductFieldCoordinates.lean`)
gives coordinates in one factor of a product decomposition that is already given. Here the
field `L` and the zeroth coordinate `ι` are prescribed, and the coordinates are the explicit
twisted maps `ι ∘ σ^i`. This is the form needed when `L` is a concrete field with known
properties, for instance the image of `K_w ⊗ L` in an algebraic closure. The construction is
the cyclic product presentation of Henniart–Lemaire, *Changement de base et induction
automorphe pour GL_n en caractéristique non nulle*, §I.2.1 (printed pp. 10–11).

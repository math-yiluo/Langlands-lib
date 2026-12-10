# Self-dual unit measures of scaled reduced-trace forms on products of central simple algebras

Let `k` be a nonarchimedean local field, `K_i / k` finite separable extensions and `A_i` central
simple `K_i`-algebras.

## Main declarations

- `scaledReducedTraceForm k K A c`: the `k`-bilinear form `(X, Y) ↦ Tr_{K/k}(c · Trd(X Y))` on a
  central simple `K`-algebra `A`, for `c ∈ K`. It is symmetric (`scaledReducedTraceForm_isSymm`)
  and, for `c ≠ 0` and `K / k` finite separable, nondegenerate
  (`scaledReducedTraceForm_nondegenerate`).
- `map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar`: let `e : C ≃ₐ[k] ∏ A_i` identify a
  finite-dimensional `k`-algebra `C` with a bilinear form `B` with the product, so that
  `B(a, b) = ∑_i Tr_{K_i/k}(c_i · Trd(e(a)_i e(b)_i))` with `c_i ≠ 0`. Then the unit Haar measure
  of the self-dual measure of `B` for a character `ψ` of `k`, carried to `∏ A_iˣ`, is
  `Measure.pi (fun i => reducedTraceUnitHaar K_i A_i ψ_i)` with `ψ_i(t) = ψ(Tr_{K_i/k}(c_i t))`
  (the scaled trace pullback of `ψ`).
- `map_map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar`: the same through an
  intermediate isomorphism `C ≃ C' ≃ ∏ A_i`.
- `pairingSelfDualMeasure_eq_tracePullback`: if a `k`-form `B` on `V` is `Tr_{F/k}` of an `F`-form
  `B'`, the self-dual measure of `B` for `ψ` is the self-dual measure of `B'` for the trace
  pullback of `ψ` to `F`; the two bicharacters coincide.
- `sigmaFinite_reducedTraceUnitHaar`: the reduced-trace unit Haar measure is σ-finite.

## Proofs

For the product statement, `B` is the pullback by `e` of the orthogonal sum `piBilinForm B'` of
the scaled forms `B'_i`, so it is symmetric and nondegenerate. The unit Haar measure construction
commutes with the ring isomorphism `e` (`map_unitHaarOfAdditive_ringEquiv`, using that the units
of a finite-dimensional algebra are open, `finiteAlgebra_isOpenEmbedding_unitsVal`), the self-dual
measure is carried by the isometry `e` to the self-dual measure of the orthogonal sum
(`map_pairingSelfDualMeasure_of_isometry`), and the self-dual measure and the unit Haar measure of
an orthogonal sum are the products (`selfDualPi`). The factors agree with the reduced-trace unit
Haar measures by definition, since both bicharacters are `(Y, X) ↦ ψ(Tr_{K_i/k}(c_i · Trd(Y X)))`.

## Origin

The self-dual measure of an orthogonal sum is the product of the self-dual measures (Tate's
thesis; A. Weil, *Basic Number Theory*, Chapter VII). The reduced trace form `Trd(XY)` of a central
simple algebra is the standard nondegenerate form used to normalize Haar measures on inner forms.

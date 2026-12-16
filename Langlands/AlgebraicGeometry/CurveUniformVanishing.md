# Uniform vanishing of `H¹` for twists of a vector bundle on a curve

Module: `Langlands.AlgebraicGeometry.CurveUniformVanishing`.

## Mathematical origin

In the proof of Proposition 5.7.2 of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(Publ. Math. IHÉS 111 (2010); printed p. 103), the map from the Hitchin base to the
product of truncated local values `∏_i 𝔠(Ō_{x_i} / ε^{N_i} Ō_{x_i})` at distinct geometric
points `x_i` is asserted to be surjective "pour `deg(D)` très grand". The base is a space of
sections of a vector bundle built from twists `D^{⊗ e}` of a fixed vector bundle on `X`, and
the points live on the curve over an algebraic closure. Surjectivity follows from
`H¹(X_K, F_K ⊗ D_K^{⊗ e}(-Σ N_i x_i)) = 0`. For "très grand" to give one threshold that works
for all such points and all algebraically closed `K`, the vanishing must hold uniformly in the
extension `K` and in the line bundle, depending only on its degree. This module states that
uniform vanishing. It is a derived statement supporting Ngô's argument, not a statement
printed in the source.

## `UniformVanishingStatement`

Data and hypotheses, quantified over a universe `u`:

- `k` a field and `X` a scheme over `Spec k` whose structure morphism is smooth of relative
  dimension one, proper and geometrically connected;
- `F` an `𝒪_X`-module and `r : ℕ` with `Langlands.Scheme.Modules.IsLocallyFreeOfRank F r`
  (locally free of rank `r`).

Conclusion: there is an integer `d₀` such that for every field `K` with a `k`-algebra structure
and every invertible module `L` on `X_K = pullback (X ↘ Spec k) (Spec.map (algebraMap k K))`
with `d₀ ≤ L.degree K`, the group `H¹(X_K, F_K ⊗ L)` is zero (stated as `Subsingleton`).
Here `F_K` is `Scheme.Modules.pullback` of `F` along the first projection `X_K ⟶ X`, and
`L.degree K` is the Weil-conjectures API degree `χ(L) - χ(𝒪_{X_K})` over `K`, for the
structure of `X_K` as a scheme over `Spec K` given by the second projection.

The bound `d₀` depends on `F` only, not on `K` or `L`. In particular `K` ranges over
algebraically closed extensions, and `L` over the line bundles `D_K^{⊗ e} ⊗ 𝒪(-Σ N_i x_i)`,
whose degree is `e · deg D - Σ N_i` for `K`-points `x_i`.

## Mathematical justification

Over `k`, the curve is integral (smooth and geometrically connected), and `F` admits a
filtration by subbundles with invertible subquotients `M_1, …, M_r`. Pullback to `X_K` and
tensoring with `L` are right exact, and `H²` vanishes on a curve, so `H¹(X_K, F_K ⊗ L) = 0`
once `H¹(X_K, (M_j)_K ⊗ L) = 0` for every `j`, which holds when
`deg (M_j)_K + deg L > 2g - 2`. Degrees and the genus are invariant under field extension.
Hence `d₀ = 2g - 1 - min_j deg M_j` works.

## Scope

This file states the result and does not prove it.

# Lifting truncated sections at finitely many discs of a curve

Module: `Langlands.AlgebraicGeometry.CurveTruncatedDisc`.

## Mathematical origin

In the proof of Proposition 5.7.2 of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(Publ. Math. IHÉS 111 (2010); printed p. 103), the map from the Hitchin base to the
product of truncated local values `∏_i 𝔠(Ō_{x_i} / ε^{N_i} Ō_{x_i})` at distinct geometric
points `x_i` is asserted to be surjective "pour `deg(D)` très grand". The base is a space of
global sections of a vector bundle on the curve, and a truncated local value at `x_i` is the
pullback of a section to the truncated formal disc `Spec Ō_{x_i}/ε^{N_i}` around `x_i`. This
module states the surjectivity of that restriction map, first for one curve over a field with
an explicit cohomological hypothesis, then with one degree bound that works for every field
extension of the base field. These are derived statements supporting Ngô's argument, not
statements printed in the source.

All discs here have the same length `N`. For lengths `N_i ≤ N`, the truncation
`K⟦t⟧/(tᴺ) → K⟦t⟧/(t^{N_i})` is surjective, so lifting sections over discs of length `N`
also lifts sections over discs of lengths `N_i`; a bound on the lengths therefore suffices.

## Definitions

- `truncatedDisc K N` is the affine scheme `Spec (K⟦t⟧ ⧸ (tᴺ))` for a field `K` and `N : ℕ`
  (written with `PowerSeries K` and `PowerSeries.X`). For `N = 0` it is empty.
- `truncatedDiscHom K N : truncatedDisc K N ⟶ Spec K` is `Spec.map` of the composite of
  `PowerSeries.C : K → K⟦t⟧` with the quotient map, the structure morphism of the disc over `K`.

## `RestrictionStatement`

Data and hypotheses, quantified over a universe `u`:

- `K` a field and `Y` a scheme over `Spec K` whose structure morphism is smooth of relative
  dimension one and proper;
- `n N : ℕ` and morphisms `δ i : truncatedDisc K N ⟶ Y` for `i : Fin n`, each a closed
  immersion, each a morphism over `Spec K` (`δ i ≫ (Y ↘ Spec K) = truncatedDiscHom K N`), with
  pairwise disjoint set-theoretic images.

Conclusion: there is an ideal sheaf `J : Y.IdealSheafData`, invertible (`J.IsInvertible`), whose
associated module has degree `-(n N)` over `K` (`J.toModules.degree K`), such that for every
quasi-coherent `𝒪_Y`-module `M` with `H¹(Y, J ⊗ M) = 0` (stated as `Subsingleton`) and every
family `m i ∈ Γ(δ i^* M, ⊤)`, there is one global section `s ∈ Γ(M, ⊤)` whose pullback along each
`δ i` is `m i`. The pullback of a global section is
`Langlands.Scheme.Modules.sectionPullbackLE (δ i) M` with `U = V = ⊤`.

## `UniformRestrictionStatement`

Data and hypotheses, quantified over a universe `u`:

- `k` a field and `X` a scheme over `Spec k` whose structure morphism is smooth of relative
  dimension one, proper and geometrically connected;
- `F` an `𝒪_X`-module and `r : ℕ` with `Langlands.Scheme.Modules.IsLocallyFreeOfRank F r`.

Conclusion: there is an integer `d₀` such that the following holds for every field `K` with a
`k`-algebra structure. Write `X_K = pullback (X ↘ Spec k) (Spec.map (algebraMap k K))`, viewed
over `Spec K` by the second projection, and `F_K` for `Scheme.Modules.pullback` of `F` along
the first projection. For every invertible module `L` on `X_K`, all `n N : ℕ` with
`d₀ + n N ≤ L.degree K`, all closed immersions `δ i : truncatedDisc K N ⟶ X_K` (`i : Fin n`)
over `Spec K` with pairwise disjoint images, and every family `m i ∈ Γ(δ i^* (F_K ⊗ L), ⊤)`,
there is one global section `s` of `F_K ⊗ L` whose pullback along each `δ i` is `m i`.

The bound `d₀` depends on `X` and `F` only, not on `K`, `L`, `n`, `N` or the discs. In Ngô's
situation `K` is an algebraically closed extension, `L` is a power `D_K^{⊗ e}` of the twisting
line bundle, `n` is bounded by the number of points and `N` by the lengths of the jets, so one
threshold on `deg D` works for all of them.

## Mathematical justification

For `RestrictionStatement`: for `N ≥ 1`, a closed immersion `δ i` over `K` has as image a closed
point `y_i` with residue field `K`, and since `𝒪_{Y,y_i}` is a discrete valuation ring the kernel
of `𝒪_{Y,y_i} → K⟦t⟧/(tᴺ)` is `𝔪_{y_i}^N`. The points `y_i` are distinct, so
`J = 𝒪_Y(-N Σ y_i)` is invertible of degree `-n N`. For `N = 0` the discs are empty and
`J = 𝒪_Y` works. For quasi-coherent `M`, the cokernel of `J ⊗ M → M` is `M / J M`, supported at
the points `y_i`, with global sections `⊕_i M_{y_i} / 𝔪_{y_i}^N M_{y_i} = ⊕_i Γ(δ i^* M)`. On a
noetherian scheme of dimension at most one, `H¹(J ⊗ M) = 0` implies that `H⁰(M)` surjects onto
the global sections of this cokernel, by the long exact sequences of the image factorization
and Grothendieck vanishing of `H²`.

For `UniformRestrictionStatement`: take `d₀` from the uniform vanishing of `H¹(X_K, F_K ⊗ L')`
for invertible `L'` of degree at least `d₀`, the statement
`Langlands.AlgebraicGeometry.CurveUniformVanishing.UniformVanishingStatement`. The base change
`X_K` is a smooth proper curve over `K`, and `F_K ⊗ L` is quasi-coherent. With `J` from
`RestrictionStatement` for `Y = X_K`, `J ⊗ (F_K ⊗ L) ≅ F_K ⊗ (L ⊗ J)` and
`deg (L ⊗ J) = deg L - n N ≥ d₀`, so `H¹(X_K, J ⊗ (F_K ⊗ L)) = 0` and `RestrictionStatement`
gives the lift.

## Scope

This file states the results and does not prove them.

# Banach extensions of principal-series intertwiners

The declaration is in `Langlands.NormalizedIntertwining.Archimedean`. The module defines one `Prop`-valued property of the principal series of `GL_n(F)` and proves nothing about it.

## Definition

Let `F : Type` with `RCLike F` (in practice `F = ℝ` or `ℂ`), `n : ℕ`, and `χ : ℕ → Fˣ → ℂ`. Write `G = GL_n(F)`, `K = unitaryCompact F n` (that is `O(n)` or `U(n)`), `I(χ) = principalSeries F n χ` for the smooth principal series (smooth functions `h` on `G` with `h(diag(a) u g) = principalSeriesCharacter F n χ a · h(g)` for `u` upper unipotent) and `I(χ)_K = kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n)` for its `K`-finite functions, carrying the compact action `principalSeriesRep F n χ` and the Lie algebra action `principalSeriesLie F n χ`. For a word `Xs = [X_1, …, X_l]` of real matrix directions, `iteratedRightDerivative F Xs h` is `R(X_1) ⋯ R(X_l) h`.

`PrincipalSeriesBanachExtension.{uE} F n χ` holds when the following is true for every complex Banach space `E : Type uE` and every group homomorphism `R : G →* (E →L[ℂ] E)` with `IsContinuousRepresentation R` (joint continuity of `(g, v) ↦ R(g)v`). For every complex-linear map `f : I(χ)_K → DerivativeSmoothVectors (matrixModel F n) R` with `IsSmoothGKIntertwiner F n R (principalSeriesRep F n χ) (principalSeriesLie F n χ) f`, there are

- a complex-linear map `T : I(χ) → E`,
- a finite set `S` of words of real matrix directions,
- a real constant `C`,

such that

1. `T` extends `f`: for `w ∈ I(χ)_K`, `T w` is the underlying vector of `f w` in `E` (`DerivativeSmoothVectors.derivativeCLM … [] (f w)`, the empty-word coordinate);
2. `T` intertwines right translation with `R`: if `h' = R(g)h` as functions on `G` for `h, h' ∈ I(χ)`, then `T h' = R(g)(T h)`;
3. `T` is bounded by finitely many derivative norms on `K`: if `B : ℝ` satisfies `‖(iteratedRightDerivative F Xs h)(k)‖ ≤ B` for every `Xs ∈ S` and every `k ∈ K`, then `‖T h‖ ≤ C · B`.

The property does not assert uniqueness of `T`. It places no condition on `χ`; it is meant for continuous characters `χ i` of `Fˣ`, as produced by `realPositionCharacter` and `complexPositionCharacter`.

## Source

This is a derived formulation of the conclusion of the Casselman–Wallach theorem for the minimal principal series, following Bernstein–Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, arXiv:0812.1684v3, registered as `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`: Theorem 10.6 (PDF p.45), every Harish-Chandra module has a unique smooth Fréchet globalization of moderate growth, and Proposition 11.2 (PDF pp.46–47), a `(𝔤, K)`-map from the Harish-Chandra module into the `K`-finite vectors of a smooth representation of the Schwartz algebra lifts uniquely to a continuous `G`-map on that globalization.

For continuous characters `χ i`, the smooth principal series `I(χ)`, topologized by the seminorms `h ↦ sup_K |R(X_1) ⋯ R(X_l) h|`, is a smooth Fréchet representation of moderate growth with `K`-finite vectors `I(χ)_K`, so it is the globalization of Theorem 10.6. The smooth vectors of a Banach representation form a smooth representation of the Schwartz algebra, and `f` takes values in their `K`-finite part because it is `K`-equivariant and `I(χ)_K` is a sum of finite-dimensional `K`-stable subspaces. Proposition 11.2 then gives a continuous `G`-map `I(χ) → E^∞`; composed with the inclusion `E^∞ → E`, its continuity on the Fréchet space `I(χ)` is the bound in condition 3. The Lean property records this conclusion; it does not formalize the comparison of `I(χ)` with the globalization, or of `DerivativeSmoothVectors` with the smooth vectors of Bernstein–Krötz.

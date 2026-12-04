# Integrals over `Γ \ G(𝔸)¹` as weighted integrals over `Γ \ G(𝔸)`

Module `Langlands.Global.AdelicSplitCentreWeightedQuotient`, namespace
`Langlands.Global.SplitCentreCoordinates`.

## Purpose

Lapid's integral `I_P` (*On Arthur's asymptotic inner product formula of truncated Eisenstein
series*, 2011, §5.2, p.320) is a sum over the standard parabolic subgroups `R ⊆ P`, and its
`R`-term is an integral over `R(F) \ G(𝔸)¹`, while the Iwasawa decomposition gives coordinates
on `G(𝔸)`. This module replaces an integral over `Γ' \ G(𝔸)¹`, such as one `R`-term, by an
integral over `Γ \ G(𝔸)`. For an eigenfunction `F` of the central points, with
`F(z(y) g) = E(y) F(g)`, the integrand on `Γ \ G(𝔸)` is `F(g) θ(Y(g)) / E(Y(g))`, where `Y(g)`
are the central coordinates of `g`. It has two separate ingredients:

* a weight `θ` on the central coordinates `ℝ^m ≅ 𝔞_G` with `∫ θ = 1`, which makes the integral
  along `𝔞_G` equal to `1`;
* the division by `E(Y(g))`, which cancels the eigencharacter: for `n ∈ G(𝔸)¹`,
  `F(n z(y)) / E(y) = F(n)` does not depend on `y`.

The setting is that of the module `Langlands.Global.AdelicSplitCentreLebesgueCoordinates`: a
split component of `G` with central points `z(y)`, `y ∈ ℝ^m` (`centralPoint`), central
coordinates `Y(g)` (`centralCoordinate`), a Haar measure `μ₁` on `G(𝔸)¹` and a function
`s : ℝ^m → G(𝔸)` such that the Haar measure of `G(𝔸)` is `dμ₁ · dy` along `s`.

## Statements

* `centralCoordinate_normOne_mul`: `Y(n g) = Y(g)` for `n ∈ G(𝔸)¹`. Proof: write
  `g = n' z(Y(g))` with `n' ∈ G(𝔸)¹` and apply `centralCoordinate_mul_centralPoint` to `n n'`.
* `integrable_integral_quotient_iff_normOne_of_central`. Let `Γ'` be a discrete subgroup of
  `G(𝔸)¹` with discrete image `Γ` in `G(𝔸)`, `F` a measurable function on `G(𝔸)`, left
  invariant under `Γ`, with `F(z(y) g) = E(y) F(g)` for a measurable nowhere vanishing function
  `E` on `ℝ^m`, and `θ` a measurable function on `ℝ^m` with `∫ θ = 1`. Put
  `Φ(g) = F(g) θ(Y(g)) / E(Y(g))`. Then `Φ` is integrable on `Γ \ G(𝔸)` for the quotient of the
  Haar measure if and only if `F` is integrable on `Γ' \ G(𝔸)¹` for the quotient of `μ₁`, and
  `∫_{Γ \ G(𝔸)} Φ = ∫_{Γ' \ G(𝔸)¹} F`.

## Proof

The second statement is `integrable_integral_quotient_iff_normOne` of the module
`Langlands.Global.AdelicSplitCentreLebesgueCoordinates`, which treats a function `Φ` with
`Φ(n z(y)) = F₁(n) θ(y)` for `n ∈ G(𝔸)¹`. Its hypotheses hold for `F₁ = F|_{G(𝔸)¹}`: `Φ` is left
invariant under `Γ` because `F` is and `Y(n g) = Y(g)`; and for `n ∈ G(𝔸)¹`,
`Y(n z(y)) = y` and `F(n z(y)) = F(z(y) n) = E(y) F(n)` since the central points commute with
all points (`centralPoint_commute`), so `Φ(n z(y)) = E(y) F(n) θ(y) / E(y) = F(n) θ(y)`.

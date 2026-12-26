# Global Theorem 1′ from Global Theorem 1: the coefficients

This module proves `OrbitalComparisonOfEllipticStatement` of the module
`EndoscopicLevel` as the theorem `orbitalComparisonOfElliptic`. The statement is
the coefficient part of Corollary 10.4 in J. Arthur, *A stable trace formula I.
General expansions* (2002), p. 141.

## Supports of the elliptic coefficients

For coefficient families `C` on a basis `D` satisfying
`CoefficientFamilies.EllipticInputs`:

* `bEll_mem`: `b_ell(δ) ≠ 0` implies `δ ∈ C.ΔEell`. The residual coordinates
  are the coordinates of the invariant elliptic distribution minus the proper
  sum. A nonzero coordinate comes either from an elliptic `γ` with nonzero
  inverse coefficient at `δ`, or from a lower elliptic pair whose image is `δ`.
* `aEndEll_mem`: `a^E_ell(γ) ≠ 0` implies `γ ∈ C.ΓEell`. The distribution with
  coordinates `C.endoscopicCoordinates .elliptic` is the proper sum plus, for
  quasisplit `G`, the residual. Hence a nonzero coordinate at `γ` gives an
  element of `C.ΔEell` whose transfer row is nonzero at `γ`.
* `Γell_subset`: every `γ ∈ D.Γell` lies in `C.ΓEell`. Writing the basis
  vector of `γ` in the extended basis and taking its own coordinate gives
  `1 = Σ_δ Δ(γ,δ) Δ(δ,γ)`. So some `δ` has both factors nonzero, and this `δ`
  lies in `C.ΔEell` through its first defining clause.

## The elliptic rows

`endoscopicRow_eq`: let `J` be a set of products for bases on `V ⊆ S` and `C`
the coefficient families on `S`. Assume `EllipticInputs`, Global Theorem 1(a)
on `S` on admissible elements, and admissibility of each product `e × k` in
`C.ΓEell`. Then for every function `r` on the bounded classes,

`Σ_{k ∈ K^{V,E}_ell} a^E_ell(e × k) r(k) = Σ_{k ∈ K^V_ell} a_ell(e × k) r(k)`.

The proof compares the two sums term by term after writing each as a sum of
indicator functions over all classes. Neither sum needs to be finite.
`a^E_ell(e × k) = a_ell(e × k)` for every `k`: by Global Theorem 1 if
`e × k ∈ C.ΓEell`, and because both vanish otherwise (by `aEndEll_mem`, and by
`Γell_subset` with `EllipticInputs`). If this common value is nonzero, then
`e × k` is elliptic, so `k` lies in both class sets.

`bEllS_eq_zero`: if `d` is not in the stable basis on `V`, every product
`d × ℓ` in the stable basis on `S` has `d` stable, and the products in
`C.ΔEell` are admissible, then the coefficient (8.7) of `d` vanishes. Each
`b_ell(d × ℓ)` is zero: by Global Theorem 1(b) when `d × ℓ ∈ C.ΔEell`, since
`d × ℓ` is then outside `C.Δell`, and by `bEll_mem` otherwise.

## The theorem

For `γ ∈ L.ΓE`, the hypotheses about large `S` are combined into one filter
statement together with `V ⊆ S`, and a single `S` with all of them is chosen
(the filter `atTop` on finite sets is nontrivial). At this `S`, (2.8) gives
`a^G(γ) = fullRow + properRow` and (10.10) gives
`a^{G,E}(γ) = fullEndoscopicRow + properEndoscopicRow`. The full rows agree by
`endoscopicRow_eq` for `G`. The proper rows agree Levi subgroup by Levi
subgroup and coordinate by coordinate. A coordinate `μ` with
`resΓ(γ, μ) = 0` contributes zero on both sides, and the others agree by
`endoscopicRow_eq` for the Levi subgroup.

For quasisplit `G` and `δ ∈ L.ΔE` outside `L.Δ`, the restriction laws show
that `δ` is not in `A.D.Δ`. Otherwise `δ` would lie in `A.C.Δell`, or would
restrict with nonzero coefficient to a stable element of some `M.C.ΔEell`; in
both cases `δ ∈ L.Δ`. At a single large `S`, (10.11) gives
`b^G(δ) = fullStableRow + properStableRow`. The proper row vanishes because
every `OrbitalLevis.stableTerm` is `0` off `L.Δ`, and the full row vanishes by
`bEllS_eq_zero`.

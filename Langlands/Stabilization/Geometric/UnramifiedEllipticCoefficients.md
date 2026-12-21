# Elliptic coefficients on a large set of places

Module `Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients`.

## Setting

`G : GlobalKGroup F` is a global `K`-group over a number field `F`, `Z` a central induced torus
and `ζ : Z.Character` a central character. `V ⊆ S` are finite sets of places, with bases
`DV : DistributionBasis ζ V TV` and `DS : DistributionBasis ζ S TS` of geometric distributions
(module `Langlands.Stabilization.Geometric.DistributionBasis`). `P : UnramifiedProduct DV DS`
gives the bounded classes `k ∈ K(G^V_S)` (`Z.unramifiedClasses V S`), their orbital
distributions `σ^V_S(k)` (`P.orbital k`), the products `e × k` and the set `K^V_ell(G,S)`
(`P.ellipticClasses`) (module `Langlands.Stabilization.Geometric.UnramifiedProduct`).
`C : CoefficientFamilies DS` gives the elliptic coefficients for `S`: `C.aEll`, `C.aEndEll` on
`DS.Γ`, `C.bEll h` on `DS.ΔE` for quasisplit `G`, and the extended elliptic sets `C.ΓEell`
(Arthur's `Γ^E_ell(G,S,ζ)`) and `C.ΔEell` (Arthur's `Δ^E_ell(G,S,ζ)`) (module
`Langlands.Stabilization.Geometric.CoefficientFamilies`).

## The structure `GlobalCentralTorus.UnramifiedProduct.Indexed P`

The fields are the following.

- `product`, `pair_eq`, `product_injective`: for `e ∈ DV.Γ` and `k ∈ K(G^V_S)`, the product
  `e × k` is the single basis element `product e k` of `DS.Γ`: its coordinates `P.pair e k` are
  `Finsupp.single (product e k) 1`. Distinct pairs `(e, k)` give distinct elements. For orbital
  `e` the structure `UnramifiedProduct` already gives this (`pair_orbital`). `Indexed` asks it for
  every `e`, including the nonorbital elements of the basis for `V`. This is a condition on the
  choice of the basis for `S`: it must contain the products `γk` as elements.
- `Stable`, `stableClasses`: a type indexing Arthur's set `L^E(G^V_S)` of bounded elements of the
  extended endoscopic basis `Δ^E(G^V_S, ζ^V_S)`, and the subset `L(G^V_S)` of stable bounded
  elements.
- `stableOrbital`, `transferRow`, `transfer_law`: for `ℓ ∈ L^E(G^V_S)`, the distribution
  `σ^V_S(ℓ)` as a linear form on the tests `P.tests` of `G^V_S`, and a finitely supported row
  `Δ(ℓ, ·)` on `K(G^V_S)` with `σ^V_S(ℓ)(g) = Σ_k Δ(ℓ,k) σ^V_S(k)(g)`. The row stands for Arthur's
  normalized transfer factors `Δ_{K^V_S}(ℓ,k)` relative to the hyperspecial maximal compact
  subgroup `K^V_S`. The structure does not require `σ^V_S(ℓ)` to be stable for
  `ℓ ∈ L(G^V_S)`, nor `ℓ ↦ σ^V_S(ℓ)` to be injective.
- `productE`, `productE_apply`, `productE_injective`: for `d ∈ DV.ΔE` and `ℓ ∈ L^E(G^V_S)`, the
  product `d × σ^V_S(ℓ)` is the single element `productE d ℓ` of `DS.ΔE`. It is characterized on
  product tests by `(f ⊗ g)^E(productE d ℓ) = f^E(d) · σ^V_S(ℓ)(g)`, where `(·)^E` denotes the
  transferred linear forms `DistributionBasis.endoscopic` and `f ⊗ g` is `P.tensor f g`. Distinct
  pairs give distinct elements.

The injectivity fields allow a sum over pairs `(e, k)` to be regrouped as a sum over the basis
for `S`.

## Unramified orbital integrals

- `UnramifiedProduct.unramifiedOrbital P u k` is `σ^V_S(k)(u)` for a test `u` on `G^V_S`. For
  `u` the unit `u^V_S` of the unramified Hecke algebra this is Arthur's
  `r^G(k) = J_G(σ^V_S(k), u^V_S)`, the function `r^G_M(k)` of §2 with `M = G`. The module keeps
  `u` as a parameter.
- `Indexed.stableUnramifiedOrbital I u ℓ` is `σ^V_S(ℓ)(u)`. By `transfer_law` it equals
  `Σ_k Δ(ℓ,k) r^G(k)`, which is Arthur's definition (8.1) of `r^G_M(ℓ)` with `M = G`.

## Elliptic sets and coefficients

For `I : P.Indexed` and `C : CoefficientFamilies DS`:

- `I.endoscopicEllipticClasses C` is `K^{V,E}_ell(G,S)`, the set of `k` with
  `product e k ∈ C.ΓEell` for some `e`.
- `I.endoscopicStableClasses C` is `L^{V,E}_ell(G,S)`, the set of `ℓ` with
  `productE d ℓ ∈ C.ΔEell` for some `d`.
- `I.stableEllipticClasses C` is `L^V_ell(G,S)`, the intersection of `L^{V,E}_ell(G,S)` with
  `L(G^V_S)`.
- `I.aEllS C u e` is (8.4):
  `a^G_ell(γ, S) = Σ_{k ∈ K^V_ell(G,S)} a^G_ell(γk) r^G(k)`, with `K^V_ell(G,S)` the set
  `P.ellipticClasses`. Under `pair_eq`, `k` lies in it exactly when `product e k ∈ DS.Γell` for
  some `e`.
- `I.ellipticForm C u f` is (8.5):
  `I_ell(f, S) = Σ_{γ ∈ Γ_ell(G,V,ζ)} a^G_ell(γ, S) f_G(γ)`, with `Γ_ell(G,V,ζ)` the elliptic
  subset `DV.Γell` and `f_G(γ)` the invariant linear form `DV.invariant γ`.
- `I.aEndEllS C u e` is (8.6):
  `a^{G,E}_ell(γ, S) = Σ_{k ∈ K^{V,E}_ell(G,S)} a^{G,E}_ell(γk) r^G(k)`.
- `I.bEllS C h u d` is (8.7), for quasisplit `G` (`h`):
  `b^G_ell(δ, S) = Σ_{ℓ ∈ L^{V,E}_ell(G,S)} b^G_ell(δℓ) r^G(ℓ)`.

Arthur defines (8.6) for `γ ∈ Γ^E_ell(G,V,ζ)` and (8.7) for `δ ∈ Δ^E_ell(G,V,ζ)`. The module
defines them on the whole bases `DV.Γ` and `DV.ΔE`; only their values on Arthur's index sets are
meant to agree with his coefficients.

All sums are finite sums `∑ᶠ` over the given set. Such a sum is `0` when its support is
infinite. The module does not prove that the supports are finite. Arthur obtains finiteness for
`S` large: `K^V_ell(G,S)` is discrete in `K(G^V_S)`, and the coefficients are supported on a
discrete subset (§2, pp. 31–32).

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002):

- §2, pp. 31–32: the products `γk = γ × σ^V_S(k)` as elements of `Γ(G^Z_S, ζ_S)`, the set
  `K^V_ell(G,S)` and the function `r^G_M(k) = J_M(σ^V_S(k), u^V_S)`.
- §8, p. 104: the sets `L(G^V_S)` and `L^E(G^V_S)`, the injection `ℓ ↦ σ^V_S(ℓ)` into
  `Δ^E(G^V_S, ζ^V_S)` and the transfer factors `Δ_{K^V_S}(ℓ,k)`; p. 105: (8.1).
- §8, pp. 108–109: (8.4) and (8.5), the products `δℓ = δ × σ^V_S(ℓ)` in `Δ^E(G^Z_S, ζ_S)`, the
  sets `L^{V,E}_ell(G,S)`, `L^V_ell(G,S)`, `K^{V,E}_ell(G,S)`, and (8.6), (8.7).

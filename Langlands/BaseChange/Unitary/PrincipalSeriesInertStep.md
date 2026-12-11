# The adjacent transpositions of a fixed factor away from the middle

Let `C` be a similitude model with antidiagonal form over `S`, whose index set `W` carries a
linear order, and let `w = w̄` be a fixed index, so that `B_w` is an unramified quadratic
extension with conjugation `c`. Let `p, q` be adjacent coordinates, `q = p + 1`, with `q < q̄`
(`ī` the reversed coordinate). Write `ϖ` for the uniformizer of `B_w` and `q_w` for its residue
cardinality. This module computes the spherical intertwining integral along the Weyl element
that is `(p q)(q̄ p̄)` at `w` and the identity at the other indices. It is Casselman's rank-one
factor `c_α(χ) = (1 - q_α⁻¹ z_α)/(1 - z_α)`, `z_α = χ(α∨(ϖ))` (Casselman, *The unramified
principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §3),
for a root of the quasi-split unitary group whose root group is the additive group of the
quadratic extension `B_w`. The construction mirrors the module `PrincipalSeriesSplitStep`, with
the homomorphism `Φ : GL₂(B_w) → G` of the module `PrincipalSeriesInertBlock` in place of the
block embedding at a paired index.

## The permutation

* `revTwist_swapTwo`: the twist `revTwist c` fixes the Weyl element `w₀` of `GL₂`.
* `inertSwap p q = (p q)(q̄ p̄)`. `inertSwap_mirror`: it commutes with the reversal,
  `σ(i) = σ(ī)‾`. `inertSwap_apply_p`, `inertSwap_apply_q`: `σ(p) = q`, `σ(q) = p`.
  `inertSwap_lt`: `σ` preserves the order of every pair `i < j` other than `(p, q)` and
  `(q̄, p̄)`.
* `inertPerm w p q`: the family `(p q)(q̄ p̄)` at `w`, the identity elsewhere
  (`inertPerm_self`, `inertPerm_of_ne`); it is a mirror family (`isMirrorFamily_inertPerm`).
* `toPi_entry_of_twistPi_fixed`: the `w`-component `X` of a twist-fixed element satisfies
  `Xᵢⱼ = c((X⁻¹)_{j̄ ī})`.

## The Weyl representative

* `inertRep w hpq hq`: the permutation element of `inertPerm w p q` as a Weyl representative
  of `C.principalSeriesBorel` (`inertRep_element`).
* `inertEmbedding_swapTwo`: `Φ(w₀) = s`; consequently `s⁻¹ Φ(A) s = Φ(w₀⁻¹ A w₀)`
  (`inertRep_inv_conj`).

## The root group and the coordinate

* `upperRoot_mem_upperUnipotent`: `u(a) = !![1, a; 0, 1]` is upper unipotent.
* `inertEmbedding_upperRoot_mem_N`, `inertEmbedding_upperRoot_mem_intertwiningRadical`:
  `Φ(u(a)) ∈ U_s = U ∩ s Ū s⁻¹`, since `s⁻¹ Φ(u(a)) s = Φ(!![1, 0; a, 1])`.
* The coordinate is the entry `(p, q)` of the component at `w`: `inertCoordinate_mul` (additive
  on `N`) and `inertCoordinate_eq_zero_iff` (for `u ∈ N`, the coordinate vanishes exactly when
  `s⁻¹ u s ∈ N`). Conjugation by `s` permutes the entries of the `w`-component by `σ` and moves
  only the entries `(p, q)` and `(q̄, p̄)` below the diagonal; the entry `(q̄, p̄)` of the
  `w`-component `X` of `u` is `c((X⁻¹)_{q p}) = -c(X_{p q})` by `toPi_entry_of_twistPi_fixed`
  and `upperUnipotent_inv_entry_adjacent`, so it vanishes with the entry `(p, q)`.
  `continuous_coordinate`: every matrix entry of every component is continuous on `G`.
* `inertParam w hpq hq : B_w ≃ₜ U_s`, `a ↦ Φ(u(a))`, from `paramEquiv` (module
  `PrincipalSeriesRootParameter`), with `inertParam_apply`, `inertParam_add`.
* `inertEmbedding_upperRoot_mem_K_iff`: `Φ(u(a)) ∈ K ↔ a ∈ O_w`.

## The coroot

* `inertCoroot w hpq hq : B_wˣ →* C.T`, `x ↦ Φ(diag(x, x⁻¹))` (`inertCoroot_coe`).
* `inertCoroot_conj`: `h(x) Φ(u(a)) h(x)⁻¹ = Φ(u(x² a))`.
* `leviConj_inertCoroot`: `s⁻¹ h(x) s = h(x)⁻¹`.
* `inertCoroot_mem_K`: `h(v) ∈ K` for units `v` of order `0`.
* `inertRep_inv_mul_inertEmbedding`: for `ord a < 0`,
  `s⁻¹ Φ(u(a)) = Φ(u(a⁻¹)) · h(a⁻¹) · Φ(!![-1, 0; a⁻¹, 1])` with the first factor in `N` and the
  last in `K`, from the identity `w₀⁻¹ u(a) = u(a⁻¹) t(a)⁻¹ !![-1, 0; a⁻¹, 1]` in `GL₂`.
* `inertCorootValue w hpq hq χ = χ(h(ϖ))`.

## The spherical integral

* `hasSphericalIntegral_inertStep` (and `_abs` for `|χ|`): given the Iwasawa property `hB`,
  the normalization `hMop` of `Ū` by the torus and the modulus identity
  `δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)`, for `z = χ(h(ϖ))` with `|z| < 1`,
  `hB.HasSphericalIntegral s χ ((1 - q_w⁻¹ z)/(1 - z))`: for every `g`, the function
  `u ↦ φ_{K,χ}(s⁻¹ u g)` is integrable on `U_s` for the Haar measure giving `U_s ∩ K` volume
  `1`, with integral `(1 - q_w⁻¹ z)/(1 - z) · φ_{K,χ}(g)`. This is
  `hasSphericalIntegral_coroot` (module `PrincipalSeriesReducedStep`) applied to the data
  above.
* `principalSeriesBorel_hasSphericalIntegral_inertStep` (and `_abs`): the same with `2` a unit
  in `S` and no further hypotheses, the Iwasawa property, `hMop` and the modulus identity being
  supplied by the module `PrincipalSeriesMatrixModulus`.

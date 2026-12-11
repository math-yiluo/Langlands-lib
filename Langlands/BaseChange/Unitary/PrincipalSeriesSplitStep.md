# The adjacent transpositions of a conjugate pair of factors

Let `C` be a similitude model with antidiagonal form over `S`, whose index set `W` carries a
linear order, and let `w` be a paired index (`w < w̄`). Let `p, q` be adjacent coordinates,
`q = p + 1`. Write `B_w` for the field at `w`, `ϖ` for its uniformizer and `q_w` for its
residue cardinality. This module computes the spherical intertwining integral along the Weyl
element that transposes `p` and `q` at `w` (and the mirror coordinates at `w̄`). It is
Casselman's rank-one factor `c_α(χ) = (1 - q_α⁻¹ z_α)/(1 - z_α)`, `z_α = χ(α∨(ϖ))`
(Casselman, *The unramified principal series of p-adic groups I. The spherical function*,
Compositio Math. 40 (1980), §3), for a root of the similitude group whose root group is the
additive group of the field `B_w`.

## The embedded `GL₂`

* `pairedElement w : GL_n(B_w) →* C.G`: the unitary element with component `a` at `w` (module
  `PrincipalSeriesFactorElements`), of multiplier `1`; `toPi_pairedElement_self`,
  `toPi_pairedElement_of_ne` give its components, and it is twist-fixed
  (`twistPi_toPi_pairedElement`).
* `ne_of_adjacent`, `lt_of_adjacent`: `p ≠ q` and `p < q`.
* `splitEmbedding w hpq = Φ : GL₂(B_w) →* C.G`: `pairedElement w` composed with the block
  embedding of `GL₂` at `(p, q)` (module `PrincipalSeriesBlockEmbedding`).
  `splitEmbedding_mem_N`, `splitEmbedding_mem_oppositeRadical`, `splitEmbedding_mem_T`,
  `splitEmbedding_mem_K`: `Φ` maps upper (lower) unipotent, diagonal and integral matrices with
  integral inverse into `C.N`, `C.oppositeRadical`, `C.T` and `C.K`.

## The Weyl representative

* `rev_swap_rev`: `(p q)` conjugated by the reversal `i ↦ ī` is `(p̄ q̄)`.
* `splitPerm w p q`: the permutation family `(p q)` at `w`, `(p̄ q̄)` at `w̄`, identity
  elsewhere (`splitPerm_self`, `splitPerm_bar`, `splitPerm_of_ne`); it is a mirror family
  (`isMirrorFamily_splitPerm`).
* `splitRep w`: its permutation element as a Weyl representative of
  `C.principalSeriesBorel` (`splitRep_element`).
* `splitEmbedding_swapTwo`: `Φ(w₀) = s` for the Weyl element `w₀` of `GL₂`; consequently
  `s⁻¹ Φ(A) s = Φ(w₀⁻¹ A w₀)` (`splitRep_inv_conj`).

## The root group and the coordinate

* `splitEmbedding_upperRoot_mem_N`, `splitEmbedding_upperRoot_mem_intertwiningRadical`:
  `Φ(u(a)) ∈ U_s = U ∩ s Ū s⁻¹`, since `s⁻¹ Φ(u(a)) s = Φ(!![1, 0; a, 1])`.
* The coordinate is the entry `(p, q)` of the component at `w`:
  `splitCoordinate_splitEmbedding` (`Φ(A)` has coordinate `A₀₁`), `splitCoordinate_mul`
  (additive on `N`), `splitCoordinate_eq_zero_iff` (for `u ∈ N`, the coordinate vanishes
  exactly when `s⁻¹ u s ∈ N`, because conjugation by `s` permutes the entries of the
  components and moves only the entry `(p, q)` at `w` and its mirror at `w̄` below the
  diagonal), `continuous_splitCoordinate`. `toPi_mem_upperUnipotent` reads off the components
  of an element of `N`.
* `continuous_splitEmbedding`: `Φ` is continuous (criterion `continuous_of_twistPi`).
* `splitParam w hpq : B_w ≃ₜ U_s`, `a ↦ Φ(u(a))`, from `paramEquiv` (module
  `PrincipalSeriesRootParameter`), with `splitParam_apply`, `splitParam_add`.
* `splitEmbedding_upperRoot_mem_K_iff`: `Φ(u(a)) ∈ K ↔ a ∈ O_w`.

## The coroot

* `splitCoroot w hpq : B_wˣ →* C.T`, `x ↦ Φ(diag(x, x⁻¹))` (`splitCoroot_coe`).
* `splitCoroot_conj`: `h(x) Φ(u(a)) h(x)⁻¹ = Φ(u(x² a))`.
* `leviConj_splitCoroot`: `s⁻¹ h(x) s = h(x)⁻¹`.
* `splitCoroot_mem_K`: `h(v) ∈ K` for units `v` of order `0`.
* `splitRep_inv_mul_splitEmbedding`: for `ord a < 0`,
  `s⁻¹ Φ(u(a)) = Φ(u(a⁻¹)) · h(a⁻¹) · Φ(!![-1, 0; a⁻¹, 1])` with the first factor in `N` and the
  last in `K`, from the identity `w₀⁻¹ u(a) = u(a⁻¹) t(a)⁻¹ !![-1, 0; a⁻¹, 1]` in `GL₂`.
* `splitCorootValue w hpq χ = χ(h(ϖ))`.

## The spherical integral

* `hasSphericalIntegral_splitStep` (and `_abs` for `|χ|`): given the Iwasawa property `hB`,
  the normalization `hMop` of `Ū` by the torus and the modulus identity
  `δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)`, for `z = χ(h(ϖ))` with `|z| < 1`,
  `hB.HasSphericalIntegral s χ ((1 - q_w⁻¹ z)/(1 - z))`: for every `g`, the function
  `u ↦ φ_{K,χ}(s⁻¹ u g)` is integrable on `U_s` for the Haar measure giving `U_s ∩ K` volume
  `1`, with integral `(1 - q_w⁻¹ z)/(1 - z) · φ_{K,χ}(g)`. This is
  `hasSphericalIntegral_coroot` (module `PrincipalSeriesReducedStep`) applied to the data
  above.
* `principalSeriesBorel_hasSphericalIntegral_splitStep` (and `_abs`): the same with `2` a
  unit in `S` and no further hypotheses, the Iwasawa property, `hMop` and the modulus identity
  being supplied by the module `PrincipalSeriesMatrixModulus`.

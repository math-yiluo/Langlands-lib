# The middle reflection of a fixed factor of even size

Let `C` be a similitude model with antidiagonal form over `S`, whose index set `W` carries a
linear order, and let `w = w̄` be a fixed index, so that `B_w` is an unramified quadratic
extension with conjugation `c`. Let `p` be the coordinate with `p̄ = p + 1` (`ī` the reversed
coordinate), which exists when the number `n` of coordinates is even. This module computes the
spherical intertwining integral along the Weyl element that is the transposition `(p p̄)` at
`w` and the identity at the other indices. It is Casselman's rank-one factor
`c_α(χ) = (1 - q_α⁻¹ z_α)/(1 - z_α)`, `z_α = χ(α∨(ϖ))` (Casselman, *The unramified principal
series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §3), for the
long root of the quasi-split unitary group in an even number of variables. Its root group is
the line `{b ∈ B_w : c(b) = -b}` at the entry `(p, p̄)`, a one-dimensional space over the fixed
field of `c`; accordingly `q_α` is the residue cardinality of the fixed field. The construction
follows the modules `PrincipalSeriesSplitStep` and `PrincipalSeriesInertStep`, with the unitary
group of `GL₂` placed at the coordinates `(p, p̄)` in place of a full `GL₂`.

## The unitary group of `GL₂`

In the namespace `Langlands.GeneralLinear`, for a commutative ring `R` with an automorphism `c`:

* `unitaryTwo c`: the subgroup of `GL₂(R)` fixed by `revTwist c` (module
  `PrincipalSeriesRevTwist`), `X ↦ J c(X)⁻ᵀ J⁻¹`; `mem_unitaryTwo` unfolds membership.
* `upperRoot_mem_unitaryTwo`: `!![1, b; 0, 1] ∈ unitaryTwo c` when `c(b) = -b`.
  `swapTwo_mem_unitaryTwo`: the Weyl element `w₀` of `GL₂` is in it, and `unitaryTwoSwap c` is
  `w₀` as an element of `unitaryTwo c`. `torusTwo_mem_unitaryTwo`: over a field,
  `diag(x, x⁻¹) ∈ unitaryTwo c` when `c(x) = x`.
* `torusTwo_mem_integralMatrices`, `lowerTwo_mem_integralMatrices`,
  `upperRoot_mem_integralMatrices`: over a field with a valuation, `diag(x, x⁻¹)` (for `x`,
  `x⁻¹` integral), `!![-1, 0; a, 1]` and `!![1, a; 0, 1]` (for `a` integral) are integral
  matrices with integral inverses.

## Parameters of the fixed field

A `FixedFieldParameter B c L` consists of

* a continuous ring homomorphism `embed = ι : L → B` with `c ∘ ι = ι`;
* a continuous additive map `retract = r : B → L` with `r(ι t) = t` for all `t`, and
  `ι(r x) = x` whenever `c(x) = x`, so that `ι` is a bijection onto the fixed field of `c`;
* `embed_mem_integer`: `ι(t)` lies in the valuation ring of `B` exactly when `t` lies in that
  of `L`;
* an element `skew = δ` of `B` with `δ ≠ 0`, `c(δ) = -δ`, and `δ`, `δ⁻¹` integral.

The intended instance is the fixed field of `c` itself, or the base field of the quadratic
extension, with its own local field structure, and `δ` a unit of `B` with `c(δ) = -δ`. This
module does not construct such parameters; it takes one as data. For such a parameter:

* `root t = ι(t) δ` lies on the skew line (`conj_root`), is additive (`root_add`), nonzero for
  `t ≠ 0` (`root_ne_zero`), and `root t` is integral exactly when `t` is
  (`root_mem_integer_iff`).
* `coord x = r(x δ⁻¹)` inverts it: `coord_root`, `coord_add`, and for `c(x) = -x`,
  `coord x = 0 ↔ x = 0` (`coord_eq_zero_iff`). `continuous_coord`, `continuous_root`.
* `rootElement t = !![1, ι(t) δ; 0, 1]` in `unitaryTwo c` (`rootElement_coe`), additive in `t`
  (`rootElement_add`).
* `torus : Lˣ →* unitaryTwo c`, `x ↦ diag(ι x, ι x⁻¹)` (`torus_coe`), with
  `torus_conj_rootElement`: `t(x) u(t) t(x)⁻¹ = u(x² t)`, and `swap_conj_torus`:
  `w₀⁻¹ t(x) w₀ = t(x)⁻¹`.

## The permutation and the embedding

* `middlePair hp`: the coordinates `(p, p̄)` as an embedding `Fin 2 ↪ Fin n`;
  `middlePair_rev`: it intertwines the reversals of `Fin 2` and `Fin n`.
* `swap_rev_mirror`: the transposition `(p p̄)` commutes with the reversal.
* `middlePerm w p`: the family `(p p̄)` at `w`, the identity elsewhere (`middlePerm_self`,
  `middlePerm_of_ne`); it is a mirror family (`isMirrorFamily_middlePerm`).
* `middleEmbedding w hp = Φ : unitaryTwo c →* G`: the unitary element of multiplier `1` whose
  `w`-component is the block embedding of `A` at `(p, p̄)` and whose other components are `1`
  (`toPi_middleEmbedding`, `toPi_middleEmbedding_self`, `toPi_middleEmbedding_of_ne`). The
  block is twist-fixed because `A` is fixed by `revTwist c` and the block sits at mirrored
  coordinates. `Φ` maps upper unipotent, lower unipotent, diagonal and integral matrices into
  `N`, `Ū`, `T` and `K` (`middleEmbedding_mem_N`, `_mem_oppositeRadical`, `_mem_T`, `_mem_K`),
  the entry `(p, p̄)` of the `w`-component of `Φ(A)` is the upper right entry of `A`
  (`middleCoordinate_middleEmbedding`), and `Φ` is continuous (`continuous_middleEmbedding`).

## The Weyl representative and the root group

* `middleRep w p`: the permutation element of `middlePerm w p` as a Weyl representative of
  `C.principalSeriesBorel` (`middleRep_element`). `middleEmbedding_swap`: it is `Φ(w₀)`; hence
  `s⁻¹ Φ(A) s = Φ(w₀⁻¹ A w₀)` (`middleRep_inv_conj`).
* `middleCoordinate_eq_zero_iff`: for `u ∈ N`, the entry `(p, p̄)` of the `w`-component
  vanishes exactly when `s⁻¹ u s ∈ N`: conjugation by `s` permutes the entries by `(p p̄)`,
  which moves only the entry `(p, p̄)` below the diagonal.
* `middleCoordinate_conj`: that entry `X` of an element of `N` satisfies `c(X) = -X`, from
  `toPi_entry_of_twistPi_fixed` and `upperUnipotent_inv_entry_adjacent`.
* For a parameter `P`: `middleEmbedding_rootElement_mem_N` and
  `middleEmbedding_rootElement_mem_intertwiningRadical`: `Φ(u(t)) ∈ U_s = U ∩ s Ū s⁻¹`, since
  `w₀⁻¹ u(b) w₀` is lower unipotent. `middleCoordinate w P g = r((g_w)_{p p̄} δ⁻¹)`, with
  `middleCoordinate_rootElement`, `middleCoordinate_mul` (additive on `N`),
  `middleCoordinate_eq_zero_iff'` (for `u ∈ N`, it vanishes exactly when `s⁻¹ u s ∈ N`, by
  `coord_eq_zero_iff` and `middleCoordinate_conj`) and `continuous_middleCoordinate`.
* `middleParam w hp P : L ≃ₜ U_s`, `t ↦ Φ(u(t))`, from `paramEquiv` (module
  `PrincipalSeriesRootParameter`), with `middleParam_apply` and `middleParam_add`.
* `middleEmbedding_rootElement_mem_K_iff`: `Φ(u(t)) ∈ K ↔ t ∈ O_L`.

## The coroot

* `middleCoroot w hp P : Lˣ →* C.T`, `x ↦ Φ(diag(ι x, ι x⁻¹))` (`middleCoroot_coe`).
* `middleCoroot_conj`: `h(x) Φ(u(t)) h(x)⁻¹ = Φ(u(x² t))`.
* `leviConj_middleCoroot`: `s⁻¹ h(x) s = h(x)⁻¹`.
* `middleCoroot_mem_K`: `h(v) ∈ K` for units `v` of `L` of order `0`.
* `middleRep_inv_mul_middleEmbedding`: for `ord a < 0`, with `b = ι(a) δ`,
  `s⁻¹ Φ(u(a)) = Φ(!![1, b⁻¹; 0, 1]) · h(a⁻¹) · Φ(k)` with
  `k = diag(δ, δ⁻¹)⁻¹ !![-1, 0; b⁻¹, 1]`; the first factor is in `N` because `c(b⁻¹) = -b⁻¹`,
  and the last is in `K` because `b⁻¹ = ι(a⁻¹) δ⁻¹` is integral. This comes from the identity
  `w₀⁻¹ u(b) = u(b⁻¹) diag(b, b⁻¹)⁻¹ !![-1, 0; b⁻¹, 1]` in `GL₂` and
  `diag(ι a, ι a⁻¹) diag(b, b⁻¹)⁻¹ = diag(δ, δ⁻¹)⁻¹`.
* `middleCorootValue w hp P χ = χ(h(ϖ_L))`, `ϖ_L` the uniformizer of `L`.

## The spherical integral

* `hasSphericalIntegral_middleStep` (and `_abs` for `|χ|`): for a nonarchimedean local field
  `L`, given the Iwasawa property `hB`, the normalization `hMop` of `Ū` by the torus and the
  modulus identity `δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)`, for `z = χ(h(ϖ_L))` with
  `|z| < 1`, `hB.HasSphericalIntegral s χ ((1 - q_L⁻¹ z)/(1 - z))`, `q_L` the residue
  cardinality of `L`: for every `g`, the function `u ↦ φ_{K,χ}(s⁻¹ u g)` is integrable on
  `U_s` for the Haar measure giving `U_s ∩ K` volume `1`, with integral
  `(1 - q_L⁻¹ z)/(1 - z) · φ_{K,χ}(g)`. This is `hasSphericalIntegral_coroot` (module
  `PrincipalSeriesReducedStep`) applied to the data above.
* `principalSeriesBorel_hasSphericalIntegral_middleStep` (and `_abs`): the same with `2` a unit
  in `S` and no further hypotheses on `G`, the Iwasawa property, `hMop` and the modulus
  identity being supplied by the module `PrincipalSeriesMatrixModulus`.

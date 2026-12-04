# The cone of the `Q`-term of Lapid's twisted integral

Module `Langlands.Global.AdelicTwistedPairingConeCoordinates`.

For standard parabolic subgroups `Q ⊆ P` the `Q`-term of Lapid's `ω`-twisted integral
`I_P(φ, ψ, τ̂_P, T, ω)` (Lapid 2011, §5.2, p.320) carries the cut-off
`τ_Q^P(H − T) τ̂_P(H − T)`. On `𝔞_Q^G` its support is a translate of one open simplicial cone with
vertex `T_Q − T_G`. This module identifies that cone in the coordinates of the module
`Langlands.Global.AdelicRelativeTruncationGammaTermConeFit` and relates these coordinates to the
coroot coordinates of the relative positive split component used in
`Langlands.Global.AdelicTwistedPairingShellIntegral`. The statements are derived from the Library
results named below; Lapid gives no details.

## Root data (namespace `Langlands.GroupScheme.ArthurRelative`)

Here `J ⊆ P ⊆ K` are finite sets of simple roots (`Δ_0^Q = J`, `Δ_0^P = P`; in the application
`K = Δ_0`), `v = splitCoordinateVector J K : ℝ^{K ∖ J} → 𝔞_0` is the map
`x ↦ ∑_α x_α (α^∨)_Q`, and `weightCoordinates J K X = (ϖ^K_α(X))_α`.

* `splitCoordinateVector_injective`: `v` is injective, because `ϖ^K_α(v(x)) = x_α`
  (`weight_splitCoordinateVector`).
* `splitCoordinateVector_weightCoordinates`: `v(weightCoordinates X) = X_Q − X_K`, the difference
  of the projections of `X` to `𝔞_Q` and to `𝔞_K` (`levelProjection`). This is
  `splitCoordinateVector_conePoint` for the empty cone, where the vertex is the point with all
  weight coordinates prescribed.
* `coneRootSet J K P`: the coordinates `α ∈ K ∖ J` with `α ∈ P`.
* `tau_mul_tauHat_splitCoordinateVector`: for `X ∈ 𝔞_0` and `x ∈ ℝ^{K ∖ J}`,
  `τ_Q^P(v(x) − X) τ̂_P^K(v(x) − X)` is `1` if `x − weightCoordinates X` lies in the cone
  `region a w (coneRootSet J K P) 0 = {y | α(v(y)) > 0 for α ∈ P ∖ J, y_α > 0 for α ∈ K ∖ P}`
  and `0` otherwise (`a = coneRootForm`, `w = coneWeightForm`). Proof: by `tau_eq`, `τ_Q^P(H) = 1`
  exactly when `α(H_Q) > 0` for `α ∈ P ∖ J`, and by `tauHat_eq`, `τ̂_P^K(H) = 1` exactly when
  `ϖ^K_α(H) > 0` for `α ∈ K ∖ P`. For `H = v(x) − X` one has
  `H_Q = v(x − weightCoordinates X) − X_K`, the roots of `K` vanish on `X_K`, and
  `ϖ^K_α(H) = x_α − ϖ^K_α(X)`.
* `re_apply_coneEquiv_pos`: if a real-linear form `λ` on `ℝ^{K ∖ J}` has `Re λ(e_α) < 0` for every
  coordinate vector, then `Re λ(coneEquiv S e_i) > 0` for every cone `S` and every `i`. By
  `cone_direction_nonneg` the vector `−coneEquiv S e_i` has nonnegative coordinates and a
  positive `i`-th coordinate, and `coneEquiv S` maps the open negative orthant onto the cone, so
  `−coneEquiv S e_i` is its `i`-th generating ray. Thus `Re λ` is negative on every generating
  ray, the convergence condition of the integral over the cone (Lapid 2011, §4, Lemma 2, p.316).

## The relative split component (namespace `Langlands.Global.ArthurTruncation`)

Here `𝓕` is the canonical standard parabolic family, `Q` the standard parabolic with
`Δ_0^Q = SQ ⊆ Δ_0`, and `Δ_0` is the finset `simpleFinset`.

* `coe_simpleFinset_subset`: the finset of simple roots is contained in the set of simple roots.
* `coneIndexEquiv SQ`, `coneIndexLinearEquiv SQ`: the bijection of `Δ_0 ∖ SQ` with the relative
  simple roots of `Q` in the family (`relativeSimpleRoots`), and the induced linear isomorphism
  `ℝ^{Δ_0 ∖ SQ} ≃ ℝ^{relativeSimpleRoots Q}`.
* `relativeSplitVector_coneIndex`: under this isomorphism the vector `∑_α y_α (α^∨)_Q` of the
  family (`relativeSplitVector`) is `splitCoordinateVector SQ Δ_0`. The projected coroots of the
  family are those of the reflection data `D` (`levelProjection_eq_family`,
  `realCoroot_eq_of_reflectionData`).
* `characterLog_relativeParabolicSplitPoint`: the logarithm in `Hom(X(P_Q), ℝ)` of the split point
  of `b` is `splitLog` of the coroot coordinates of `b`.
* `relativeSplitCoordinateDensity_toReal_eq_cexp`: the modular density of the relative Iwasawa
  coordinates at the point with coroot coordinates `x` is `e^{⟨−2ρ_Q, splitLog x⟩}`, from the
  Library identity `relativePositiveDensity_toReal` (the density is the inverse square of the
  half-modulus).
* `splitCutoff_coneIndex`: the cut-off `splitCutoff SQ SP T` of the `Q`-term, in the coordinates
  `ℝ^{Δ_0 ∖ SQ}`, is the indicator of the translate by `weightCoordinates SQ Δ_0 T` of the cone
  `region a w (coneRootSet SQ Δ_0 SP) 0`.

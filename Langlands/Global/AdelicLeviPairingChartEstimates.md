# Estimates on Siegel charts of a Levi subgroup for functions with interpolated split orbits

Module `Langlands.Global.AdelicLeviPairingChartEstimates`, namespace
`Langlands.Global.ArthurTruncation`. The statements are internal.

## Setting

`𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` of a connected reductive group `G` over
a number field, `R ⊆ Q` are the standard parabolic subgroups with `Δ_0^R = SR ⊆ SQ = Δ_0^Q`, `M_Q`
is the Levi component of `Q` with its intrinsic standard family, and `K'` is a compact subgroup of
`M_Q(𝔸)` with `(P_0 ∩ M_Q)(𝔸) K' = M_Q(𝔸)`. As in the module
`Langlands.Global.AdelicLeviTwistedPairingConvergence`, the quotient
`(R ∩ M_Q)(F) \ M_Q(𝔸)¹` is covered by the chart points

`m = n · b · x · y · κ`,

with `n` in the adelic points of the unipotent radical `U_{R,Q}` of `R ∩ M_Q`, `b` in the relative
positive split component `A_R^Q` of `R ∩ M_Q` (coroot coordinates `y_α(b)`, relative split vector
`v(y(b))`), `x` in the chamber with threshold `t` of the Siegel torus of `M_R`, `y` in a compact
subset `Ω_M` of `M_R(𝔸)` and `κ ∈ K'`. Write `ι : M_Q(𝔸) → G(𝔸)` for the inclusion,
`σ(x) = 1 + ∑_β |log |β(x)||` (`siegelRootLogSize`) and `H_0` for the height
(`ArthurTruncation.height`).

The theorem `exists_leviPairing_chart_bound` of the module
`Langlands.Global.AdelicLeviTwistedPairingConvergence` bounds the integrand of the `R`-term of the
twisted Levi integral at the chart points with a loss `e^{r ∑_α |y_α(b)|}` in the direction of
`A_R^Q`; that is enough when `Re ω` is very negative. For the convergence near `ω = 0` of the Levi
integrals of square-integrable forms (Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, 2011, §5.2, p.320, and §7, p.324) the dependence on `b` has to be
exact. The two theorems of this module separate that dependence from the rest.

## Results

* `exists_norm_chart_le_of_interpolation`. Let `f` be a function on `G(𝔸)` such that

  1. `f(u z) = f(z)` for `u` in the adelic points of the unipotent radical of `R`;
  2. `f` has the bounds at translates of positive torus points of
     `exists_norm_relativeTruncation_positiveTorusMap_mul_le`: for a compact `Ω ⊆ G(𝔸)`, a
     threshold `τ` and a finite set `S` of characters spanning `X(T) ⊗ ℚ` there is `r ≥ 0` such
     that for every `n` there is `B` with
     `|f(a c)| ≤ B e^{r R'} e^{−n ∑_{β ∈ SR} β(H_0(a))}` for positive torus points `a` with
     `|χ(H_0(a))| ≤ R'` (`χ ∈ S`) and `β(H_0(a)) ≥ τ` (`β ∈ SR`), and `c ∈ Ω`;
  3. there are points `a_1, …, a_m` of the positive split component `A_R`
     (`StandardParabolicFamily.positiveSplitComponent`) and functions `ℓ_1, …, ℓ_m` on `A_R` with
     `f(a z) = ∑_j f(a_j z) ℓ_j(a)` for all `a ∈ A_R`, `z ∈ G(𝔸)`.

  Then for a compact `Ω_g ⊆ G(𝔸)`, a threshold `t` and a compact `Ω_M ⊆ M_R(𝔸)` there is `r ≥ 0`
  such that for every `n` there is `B ≥ 0` with

  `|f(ι(m) g)| ≤ B · (∑_j |ℓ_j(x_b)|) · e^{r σ(x)} · e^{−n ∑_{β ∈ SR} log |β(x)|}`

  at all chart points `m = n b x y κ`, all `g ∈ Ω_g` and every `x_b ∈ A_R` with the same image in
  `G(𝔸)` as `b`.

  Proof. `ι(m) g = u · x_b · a_x · c` with `u` in the adelic points of the unipotent radical of `R`
  (`map_intrinsicRadical_mem`), `a_x` the positive torus point of `x`
  (`map_positiveMap_eq`) and `c = ι(y κ) g` in the compact set `Ω_0 Ω_g`, `Ω_0 = ι(Ω_M K')`. By 1
  and 3, `f(ι(m) g) = ∑_j f(a_j a_x c) ℓ_j(x_b)`. Each `a_j` is the image of a torus point
  (`exists_torus_of_positiveSplitComponent`), so `a_j a_x c = a_x (a_j c)` with `a_j c` in the
  compact set `⋃_j a_j Ω_0 Ω_g`, and 2 applies to the torus point `a_x`. Its height is the minimal
  height of `x` in `M_Q` (`height_positiveTorusMap_eq_intrinsic`), which lies in `𝔞_0^R`, with
  `β(H_0(a_x)) = log |β(x)|` for `β ∈ SR`; hence `|χ(H_0(a_x))| ≤ C σ(x)` for the characters `χ`
  of `S` (`exists_abs_le_of_mem_corootSubspace`) and `β(H_0(a_x)) ≥ log t` on the chamber.

* `exists_chart_cutoff_exponent_le`. For a compact `Ω_M ⊆ M_R(𝔸)` and `T ∈ 𝔞_0` there is
  `M ≥ 0` such that for every `ω ∈ 𝔞_{0,ℂ}^*` there is `E` with

  `e^{Re ⟨ω, H_R(ι(m)) − H_Q(ι(m))⟩} · |τ_R^Q(H_0(ι(m)) − T)| ≤
  [β(v(y(b))) ≥ −M for all β] · e^E · e^{∑_α s_α y_α(b)}`

  at all points `m = n b x y κ` with `x` a positive point of the Siegel torus of `M_R`,
  `y ∈ Ω_M`, `κ ∈ K'`. Here `H_R`, `H_Q` are the projections of `H_0`
  (`ArthurRelative.levelProjection`), `β` runs over the simple roots of `M_Q` outside `M_R`
  (`StandardParabolicFamily.relativeSplitRootCoordinates`), and
  `s_α = Re ⟨ω, α̌_R − (α̌_R)_Q⟩` for the projected coroot `α̌_R` of such a root `α`.

  Proof. As in `exists_leviPairing_chart_bound`: `H_0(ι(m)) = v(y(b)) + H_0(x) + H_0(ι(y κ))`
  (`exists_chart_eq_torus`), `H_0(x) ∈ 𝔞_0^R` and `v(y(b)) ∈ 𝔞_R`, so
  `H_R(ι(m)) = v(y(b)) + H_R(ι(y κ))`, and `ι(y κ)` stays in the compact set `Ω_0`. If
  `τ_R^Q(H_0(ι(m)) − T) ≠ 0`, then `β(H_R(ι(m)) − T_R) > 0` for the simple roots `β` of `M_Q`
  outside `M_R`, whence `β(v(y(b))) ≥ −M` with `M` a bound of `|β(H_R(c) − T_R)|` on `Ω_0`. The
  exponent is `Re ⟨ω', v(y(b))⟩ + Re ⟨ω', H_R(ι(y κ))⟩` with `ω' = ω ∘ (1 − (·)_Q)`, the first term
  is `∑_α s_α y_α(b)`, and `E` bounds the second on `Ω_0`.

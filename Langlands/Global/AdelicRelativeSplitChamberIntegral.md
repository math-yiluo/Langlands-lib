# Exponential integrals over a chamber of the relative split component

Module `Langlands.Global.AdelicRelativeSplitChamberIntegral`. The statements are internal.

## Setting

Let `P = P_J` be a standard parabolic subgroup of a standard parabolic family `fam` of a connected
reductive group `G` over a number field. The relative positive split component `B` of `P` (the
positive points of the split component `A_P` with norm one in `G(𝔸)`,
`relativePositiveSubgroup`) has the coroot coordinates `y = (y_α)_{α ∈ Δ_P}`
(`StandardParabolicFamily.relativeSplitCoordinatesEquiv`); the height of the point with coordinates
`y` is the relative split vector `v(y) = ∑_α y_α α̌_P` (`relativeSplitVector`), where `α̌_P` is the
projection to `𝔞_P` of the coroot of the simple root `α` outside `Δ_0^P`
(`projectedSimpleCoroot`).

The module `Langlands.Global.AdelicTwistedPairingSplitIntegral` proves the finiteness of integrals
over `B` of functions supported in a translated orthant `{y_α > c_α}` of the coroot coordinates.
The present module treats functions supported in a translated chamber
`{β(v(y)) ≥ −M for all β ∈ Δ_P}` of the root coordinates. The two conditions differ: the roots
`β ∈ Δ_P` restricted to `𝔞_P` and the coordinates `y_α` are related by an invertible matrix, which
is not diagonal in general.

The integrals are those over `A_R^Q` in the proof of the convergence near `ω = 0` of the twisted
Levi integrals of truncated square-integrable forms (Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, 2011, §5.2, p.320). There the chamber contains the
points of the Siegel chart where Arthur's cutoff `τ_R^Q(H_0(m) − T)` is nonzero. At a chart point
`m = n b x y κ` of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` the projection of the height to `𝔞_R` is
`H_R(m) = v(y(b)) + H_R(y κ)`, with `y κ` in a compact set, and `τ_R^Q(H_0(m) − T) ≠ 0` forces
`β(H_R(m) − T_R) > 0` for the simple roots `β` of `M_Q` outside `M_R`. The compact part
`H_R(y κ)` of the height and `T` therefore give a common lower bound `β(v(y(b))) ≥ −M`. This
inclusion is part of `exists_chart_cutoff_exponent_le` in the module
`Langlands.Global.AdelicLeviPairingChartEstimates`. The chamber can also contain points where the
cutoff vanishes: the convergence proof bounds the cutoff by the indicator function of the
chamber, and the present module bounds the resulting integral over the chamber.

In that proof the exponents of the constant terms along `R` for the ordinary action of `A_R` are
`λ = μ + ρ_R`, with Lapid's normalized exponents `μ` (§2, (1), p.311). The real parts of the
normalized exponents `μ` of the forms of `A²_Q` are combinations of the simple roots with negative
coefficients (the necessity direction of Mœglin–Waldspurger, *Spectral decomposition and
Eisenstein series*, 1995, I.4.11, p.74, stated there for forms with a unitary central character
that are square-integrable modulo the centre, as Lapid applies it to the forms of `A²_P` in the
proof of Lemma 6, 2011, §6, p.322). After the shift `ρ_R` cancels against the modulus of the
measure, these coefficients give the exponents `D_β < 0` of the bound.

## Results

* `one_add_pow_le_inv_pow_mul_exp`. For `s ≥ 0`, `0 < δ' ≤ 1` and `N δ' ≤ δ`,
  `(1 + s)^N ≤ δ'^{-N} e^{δ s}`: indeed `1 + s ≤ δ'^{-1} (1 + δ' s) ≤ δ'^{-1} e^{δ' s}`.

* `lintegral_chamber_exp_lt_top`. Let `κ` be a finite type, `t` a linear endomorphism of `ℝ^κ`
  with `∑_α |y_α| ≤ c ∑_β |t(y)_β|` for a constant `c ≥ 0`, and `D_β`, `w_α`, `ε ≥ 0` real numbers
  with `|w_α| ≤ ε` and `D_β + ε c < 0`. Then for all real `M`, `A` and every natural number `N`

  `∫_{t(y)_β ≥ −M for all β} A e^{∑_β D_β t(y)_β + ∑_α w_α y_α} (1 + ∑_α |y_α|)^N dy < ∞`

  (as a lower integral of the function extended by `0` and clipped to `[0, ∞]`).

  Proof. Choose `g > 0` with `D_β + ε c + g ≤ 0` for all `β`, `δ = g / (2 (c + 1))` and
  `δ' = min(1, δ / (N + 1))`, and put `k = (ε + δ) c`; then `D_β + k < 0`. With `Y = ∑_α |y_α|`
  and `S = ∑_β |t(y)_β|` one has `∑_α w_α y_α ≤ ε Y`, `(1 + Y)^N ≤ δ'^{-N} e^{δ Y}` and
  `(ε + δ) Y ≤ k S`, so that on the domain the integrand is at most
  `|A| δ'^{-N} e^{∑_β (D_β t(y)_β + k |t(y)_β|)}`, and the domain is contained in
  `{t(y)_β > −M − 1}`. The hypothesis makes `t` injective, hence a linear isomorphism; the image of
  Lebesgue measure under `t` is a Haar measure, hence a multiple of Lebesgue measure. So the
  integral is at most a constant times
  `∫_{x_β > −M − 1} e^{∑_β (D_β x_β + k |x_β|)} dx`, which is finite by
  `lintegral_orthant_exp_abs_lt_top` of the module
  `Langlands.Global.AdelicTwistedPairingSplitIntegral`.

* `StandardParabolicFamily.relativeSplitRootCoordinates`. The linear endomorphism
  `y ↦ (β(v(y)))_{β ∈ Δ_P}` of `ℝ^{Δ_P}`: the root coordinates of the vector with coroot
  coordinates `y`. `relativeSplitRootCoordinates_apply` is its defining formula.

* `StandardParabolicFamily.exists_sum_abs_le_relativeSplitRootCoordinates`. There is `C ≥ 0` with
  `∑_α |y_α| ≤ C ∑_β |β(v(y))|` for all `y`. This is
  `exists_sum_abs_le_of_relativeSplitVector` of the module
  `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction`, in which the roots `β`
  run over the simple roots outside `Δ_0^P`, rewritten with the index type `Δ_P`.

* `StandardParabolicFamily.lintegral_relativePositive_chamber_lt_top`. Let `D_β < 0` for
  `β ∈ Δ_P`. There is `ε > 0` such that for all `w` with `|w_α| ≤ ε`, all `M`, `A`, `N`, every
  Haar measure `da` on `B` and every function `Ψ : B → [0, ∞]` with

  `Ψ(b) ≤ [β(v(y)) ≥ −M for all β] · A e^{∑_β D_β β(v(y)) + ∑_α w_α y_α} (1 + ∑_α |y_α|)^N`,
  `y = y(b)`,

  the integral `∫_B Ψ(b) db` is finite.

  Proof. With `C` as in the previous item, `ε` is chosen with `D_β + ε C < 0` for all `β` (`ε = 1`
  when `Δ_P` is empty). The coordinates `y : B → ℝ^{Δ_P}` carry `da` to a multiple of Lebesgue
  measure (`exists_measurePreserving_relativeSplitCoordinatesEquiv`), and
  `lintegral_chamber_exp_lt_top` applies to `t = relativeSplitRootCoordinates`.

# Split orbits with negative exponents on a chamber of the relative split component

Module `Langlands.Global.AdelicSplitOrbitChamberEstimates`. The statements are internal. They
are the inequalities behind the convergence near `ω = 0` of the twisted Levi integrals of
truncated square-integrable forms (Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, 2011, §5.2, p.320), proved in the module
`Langlands.Global.AdelicLeviPairingSquareIntegrableKernel`.

## Elementary inequalities (namespace `Langlands.Global`)

* `exists_norm_le_of_mem_polynomialFunctions`. A polynomial function `p` of degree at most `n` on
  `ℝ^κ` (`polynomialFunctions`: the complex span of the products of at most `n` real linear forms)
  satisfies `|p(y)| ≤ B (1 + ∑_α |y_α|)^n` for a constant `B ≥ 0`. Proof by induction on the span:
  a linear form `ℓ` satisfies `|ℓ(y)| ≤ (∑_α |ℓ(e_α)|)(1 + ∑_α |y_α|)`.

* `exists_neg_forall_le`. A finite family of negative real numbers has a negative upper bound.

* `sum_le_of_chamber_orbit`. Let `κ` be a finite type, `t_β ≥ −M` and `d_{lβ} ≤ D_β` real numbers
  (`β ∈ κ`, `l = 1, …, k`), and `h, Y, B_{jl} ≥ 0`. If
  `a_j ≤ ∑_l h e^{∑_β d_{lβ} t_β} B_{jl} Y` for `j = 1, …, m`, then

  `∑_j a_j ≤ h Y e^{∑_β D_β t_β} ∑_{j,l} B_{jl} e^{∑_β (D_β − d_{lβ}) M}`.

  Proof: `d t ≤ D t + (D − d) M` for `t ≥ −M` and `d ≤ D`.

* `chart_product_le_of_interpolation`. If `A ≤ B₁ Θ₁ e^{r₁ σ} e^{−n Λ}`, `B ≤ B₂ Θ₂ e^{r₂ σ}`,
  `X ≤ R` and `e^{(r₁ + r₂) σ − n Λ} ≤ C' δ s`, with `B, X, B₁, B₂, Θ₁, Θ₂ ≥ 0`, then
  `A B X ≤ B₁ B₂ C' (R Θ₁ Θ₂) δ s`.

* `density_mul_le`. If `h² ρ = 1`, `ρ ≥ 0`, `0 ≤ Θ₁ ≤ h Y₁ E₁ G₁` and `0 ≤ Θ₂ ≤ h Y₂ E₂ G₂`,
  then `ρ Θ₁ Θ₂ ≤ G₁ G₂ E₁ E₂ Y₁ Y₂`.

* `density_mul_chart_le`. The same with `Y_i = Y^{n_i}` and `E_i = e^{∑_β D_{iβ} t_β}`: for
  `C ≥ 0`,
  `ρ C e^E e^S Θ₁ Θ₂ ≤ C e^E G₁ G₂ e^{∑_β (D_{1β} + D_{2β}) t_β + S} Y^{n₁ + n₂}`.

## Functions on the split component (namespace `Langlands.Global.StandardParabolicFamily`)

Let `fam` be a standard parabolic family with maximal split torus `T`.

* `characterLog_eq_splitDual_of_torusPoint`. If a point `x` of `P_J(𝔸)` has the same image in
  `G(𝔸)` as a point of `T(𝔸)` whose logarithm is the functional of a real cocharacter `v`, then
  the logarithm `H_J(x)` of `x` (`characterLog`) is the image of `v` in `𝔞_J` (`splitDual`).

* `mem_relativeSimpleRoots_iff`. `β ∈ fam.relativeSimpleRoots J` if and only if `β` is a simple
  relative root outside `Δ_0^J`.

* `exists_sum_norm_le_of_mem_splitOrbitSpace`. Let `I ≤ Q` be standard indices, and let
  `λ_1, …, λ_k` be parameters of `P_I` and `d_1, …, d_k` functions on the character lattice with
  all values negative such that

  `|x^{λ_l}| = |x^{ρ_I}| · e^{∑_{α ∈ S} d_{l,α} ⟨α, v⟩}`

  for every finite set `S` of characters with `S = Δ_0^Q ∖ Δ_0^I` and every point `x` of `P_I(𝔸)`
  with the same image in `G(𝔸)` as a point of `T(𝔸)` whose logarithm is the functional of some
  `v ∈ 𝔞_I`. Let `ℓ_1, …, ℓ_m` be functions on the positive split component `A_I` in the space
  `splitOrbitSpace I λ n` of the functions `a ↦ ∑_l a^{λ_l} p_l(H_I(a))` with polynomials `p_l`
  of degree at most `n`. Then there are real numbers `D_β < 0`, indexed by the simple roots `β`
  of `M_Q` outside `M_I` (`(fam.intrinsicStandardFamily Q).relativeSimpleRoots L` for the index
  `L` of `P_I ∩ M_Q`), and constants `G(M) ≥ 0` such that

  `∑_j |ℓ_j(x_b)| ≤ |x_b^{ρ_I}| · (1 + ∑_α |y_α(b)|)^n · e^{∑_β D_β t_β(b)} · G(M)`

  for every real `M`, every point `b` of the relative positive split component of `P_I ∩ M_Q`
  whose root coordinates `t_β(b) = β(v(y(b)))` (`relativeSplitRootCoordinates`) are at least
  `−M`, and every `x_b ∈ A_I` with the same image in `G(𝔸)` as a positive point of `T(𝔸)` whose
  logarithm is the functional of the relative split vector `v(y(b))`.

  Proof. Write `ℓ_j = ∑_l a^{λ_l} p_{jl}(H_I(a))` (`exists_eq_sum_splitOrbitMap_of_mem`). At
  `x_b` the logarithm `H_I(x_b)` is the image of `v(y(b))`, a linear function of `y(b)`, so
  `|p_{jl}(H_I(x_b))| ≤ B_{jl} (1 + ∑_α |y_α(b)|)^n`
  (`exists_norm_le_of_mem_polynomialFunctions`, `polynomialFunctions_comp_linear`). The
  hypothesis gives `|x_b^{λ_l}| = |x_b^{ρ_I}| e^{∑_β d_{l,β} t_β(b)}`, the simple roots of `M_Q`
  outside `M_I` being the set `Δ_0^Q ∖ Δ_0^I`. Take `D_β < 0` with `d_{l,β} ≤ D_β` for all `l`
  (`exists_neg_forall_le`) and apply `sum_le_of_chamber_orbit`, with
  `G(M) = ∑_{j,l} B_{jl} e^{∑_β (D_β − d_{l,β}) M}`.

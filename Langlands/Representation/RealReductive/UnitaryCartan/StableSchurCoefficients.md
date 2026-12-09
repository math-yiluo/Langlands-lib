# The Schur coefficients of the stable orbital integral on the diagonal torus

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableSchurCoefficients`.

## Setting

`G = productUnitaryGroup ι n p` is the product over `i : ι` of the unitary groups
`U(r_i, n − r_i)` with `r_i = min(p_i, n)`. `χ = charpolyCoeffs ι n p` sends `g` to the family of
coefficients of the characteristic polynomials of its factors. For angles
`θ : TorusAngles ι n = (ι × Fin n → ℝ)`, `t_θ = torusPoint ι n p θ` is the diagonal torus point with
entries `e^{iθ(i,a)}` and `V(θ) = vandermonde ι n θ = ∏_i ∏_{a<b} (e^{iθ(i,a)} − e^{iθ(i,b)})`. The
period box is `unitaryAngleBox ι n = [0, 2π)^{ι × Fin n}` with Lebesgue measure, and
`W = UnitaryWeylGroup ι n = ι → Perm (Fin n)` acts on angles by
`permuteUnitaryAngles w θ (i, a) = θ(i, w_i a)`. `N = |ι| n`.

For a measure `μG` on `G`, `c : ℝ` and `f : G → ℂ`,
`SO_f(θ) = torusStableOrbital p μG c f θ = (K_p V(θ))⁻¹ ∑_w sign(w)⁻¹ V(wθ) I_f(wθ) / (c (2π)^N)` is
the stable orbital integral on the diagonal torus (module `UnitaryCartan.TorusIntegration`), where
`I_f(θ) = torusOrbitGroupIntegral μG f θ = ∫_G f(g⁻¹ t_θ g) dμG(g)` and
`K_p = Nat.card (signatureWeylSubgroup p)`. A test function (`IsTestFunction ι n p f`) is a
compactly supported `f` of the form `g ↦ F(entries of g)` with `F` smooth.
`s_μ = torusSchurValue ι n μ` is the torus Schur function of a family of weights `μ : ι → Fin n → ℤ`
(module `UnitaryCartan.TorusSchurCompleteness`), and `χ_μ = unitaryCharacter ι n p μ` is the
Jacobi–Trudi class function on `G` of the same family (module `UnitaryCartan.CasimirShift`):
`χ_μ(g) = ∏_i det(g_i)^{m_i} det(h_{μ_{i,a} − m_i − a + b}(g_i))_{a,b}` with `m_i` the last entry
of `μ_i` and `h_k` the complete symmetric functions of the eigenvalues of `g_i`. It is defined for
every integral family and is not a representation character in general: for one factor `U(3)` and
`μ = (0, 2, 0)` its value at the identity is `−3`. For non-increasing families `μ` it is the
restriction to `G` of the character of the irreducible holomorphic representation of
`∏_i GL_n(ℂ)` with highest weight `μ` (Jacobi–Trudi and Weyl's character formula; this
identification explains the definition and is not used in the proofs). `singularCoeffs ι n` is
the closed set of coefficient families one of whose monic polynomials has
a repeated root (module `UnitaryCartan.EllipticRestriction`).

Statement (i), `UnitaryRegularStableClassMeasuresStatement ι n p` (module
`UnitaryCartan.StableClassExistence`), says that for every Haar measure `μG`, `c > 0` and regular
`γ`, stable class measures `StableClassMeasures ι n p μG γ c` exist. The two main results assume
it, because they rest on the Weyl integration formula `ellipticWeylFormula` (module
`UnitaryCartan.EllipticWeylFormula`).

## Definition

- `unitaryCharacterCoeff μG f λ = ∫_G f(g) conj(χ_λ(g)) dμG(g)`: the coefficient `β_λ(f)` of `f`
  against the Jacobi–Trudi class function `χ_λ`, for any integral family of weights `λ` (for
  non-increasing `λ`, the coefficient of `f` against an irreducible character, as explained
  above).

## Main results

- `integrableOn_vandermonde_sq_mul_torusStableOrbital hexist μG hc hf` (**integrability**):
  assume statement (i); let `μG` be a Haar measure, `0 < c` and `f` a test function. Then
  `θ ↦ ‖V(θ)‖² SO_f(θ)` is integrable on the period box.
- `setIntegral_vandermonde_sq_mul_torusStableOrbital_mul_conj hexist μG hc hf hv μ` (**the Schur
  coefficients**): assume statement (i); let `μG` be a Haar measure, `0 < c`, `f` a test function
  with `HasSmoothNonEllipticCoeffVanishing ι n p μG f` (the integral of `f · (φ ∘ χ)` over `G`
  vanishes for every smooth `φ` whose topological support meets `χ(G)` only at regular
  non-elliptic points), and `μ : ι → Fin n → ℤ` any family of weights. Then

  `∫_{[0,2π)^{ι × Fin n}} ‖V(θ)‖² SO_f(θ) conj(s_μ(θ)) dθ = (|W| / c) β_μ(f)`.

## Auxiliary results

- `IsTestFunction.exists_real_majorant hf`: for a test function `f` there is `F : G → ℝ` such that
  `g ↦ (F(g) : ℂ)` is a test function and `‖f(g)‖ ≤ F(g)` for all `g` (so `F ≥ 0`).
- `torusStableOrbital_eq_sum μG c f hθ`: if `V(θ) ≠ 0`, then
  `SO_f(θ) = K_p⁻¹ ∑_{w ∈ W} I_f(wθ) / (c (2π)^N)`.
- `integrable_torusOrbit hc hcs hθ`: for a measure `μG` that is finite on compact sets, a continuous
  compactly supported `h : G → ℂ` and `V(θ) ≠ 0`, the function `g ↦ h(g⁻¹ t_θ g)` is
  `μG`-integrable.
- `torusStableOrbital_eq_zero hθ`: if `V(θ) = 0`, then `SO_f(θ) = 0` (for every `μG`, `c`, `f`).
- `torusStableOrbital_ofReal_eq μG c F hθ`: for `F : G → ℝ` and `V(θ) ≠ 0`, `SO_F(θ)` (with `F`
  viewed as complex-valued) is the real number
  `K_p⁻¹ ∑_{w ∈ W} (∫_G F(g⁻¹ t_{wθ} g) dμG(g)) / (c (2π)^N)`.
- `torusStableOrbital_ofReal_re hc hF0 θ`: for `0 < c` and `F : G → ℝ` with `F ≥ 0`, at every `θ`,
  `SO_F(θ)` equals its real part, and its real part is `≥ 0`.
- `norm_torusStableOrbital_le hc hF hfF hθ`: for a measure `μG` that is finite on compact sets,
  `0 < c`, any `f : G → ℂ`, `F : G → ℝ` such that `g ↦ (F(g) : ℂ)` is a test function and
  `‖f(g)‖ ≤ F(g)` for all `g`, and `V(θ) ≠ 0`: `‖SO_f(θ)‖ ≤ Re SO_F(θ)`.
- `exists_regular_cutoffs`: there are functions `ρ_j` (`j : ℕ`) on coefficient families, each
  continuous with `0 ≤ ρ_j ≤ 1` and topological support disjoint from `singularCoeffs ι n`, such
  that `ρ_j(z) → 1` as `j → ∞` for every `z ∉ singularCoeffs ι n`.
- `tendsto_cutoff_mul_vandermonde_sq hρ θ Y`: if `ρ_j(z) → 1` for every `z ∉ singularCoeffs ι n`,
  then for every `θ` and `Y : ℂ`, `ρ_j(χ(t_θ)) ‖V(θ)‖² Y → ‖V(θ)‖² Y` as `j → ∞`.

## Proofs

*Majorant.* `f` is continuous with compact support `S`, so `‖f‖ ≤ B` for some `B` and the image of
`S` under the entry map `u` (a closed embedding, `isClosedEmbedding_unitaryMatrices`) lies in a
closed ball of radius `R` around `0`; put `R' = max(R, 0)`. A smooth bump `φ` on the matrix entries
(`ContDiffBump` centred at `0` with radii `R' + 1 < R' + 2`) has compact support, takes values in
`[0, 1]`, and equals `1` on the closed ball of radius `R' + 1`. Then `F = max(B, 0) · (φ ∘ u)` works: its complex version is smooth in the
entries and has compact support (`HasCompactSupport.comp_isClosedEmbedding`); on `S`, `φ(u(g)) = 1`,
so `‖f(g)‖ ≤ B ≤ F(g)`; off `S`, `f(g) = 0 ≤ F(g)`.

*Weyl average.* By `vandermonde_permuteUnitaryAngles`, `V(wθ) = sign(w) V(θ)`, so in
`SO_f(θ)` each term `sign(w)⁻¹ V(wθ) I_f(wθ)` equals `V(θ) I_f(wθ)`, and `V(θ)` cancels when it is
nonzero. When `V(θ) = 0`, `(K_p V(θ))⁻¹ = 0`.

*Integrability of the orbit integrand.* `exists_compact_unitary_orbit_support` (applied to the
compact set `{θ}`, whose circle points are distinct by `unitaryVandermonde_ne_zero_iff`) gives a
compact set containing the topological support of `g ↦ h(g⁻¹ t_θ g)`, which is continuous.

*The majorant of `SO_f`.* Each `g ↦ F(g⁻¹ t_{wθ} g)` is integrable (`V(wθ) ≠ 0`,
`vandermonde_ne_zero_permute_iff`), and `‖I_f(wθ)‖ ≤ ∫_G F(g⁻¹ t_{wθ} g) dμG`
(`norm_integral_le_of_norm_le`). Taking norms in `torusStableOrbital_eq_sum` and comparing with
`torusStableOrbital_ofReal_eq` gives `‖SO_f(θ)‖ ≤ Re SO_F(θ)`. The nonnegativity of `SO_F` follows
from `torusStableOrbital_ofReal_eq` (integrals of `F ≥ 0`, `c (2π)^N > 0`) and
`torusStableOrbital_eq_zero`.

*Cutoffs.* `IsOpen.exists_contDiff_support_eq` gives a smooth `b ≥ 0` whose support is the
complement of `singularCoeffs ι n`. Put `ρ_j = smoothTransition(2 (j + 1) b − 1)`. Its support lies
in the closed set `{b ≥ 1 / (2 (j + 1))}`, on which `b ≠ 0`, so its topological support avoids
`singularCoeffs ι n`; if `b(z) > 0`, then `ρ_j(z) = 1` as soon as `2 (j + 1) b(z) ≥ 2`.
For `tendsto_cutoff_mul_vandermonde_sq`: if `V(θ) = 0` both sides are `0`; otherwise `t_θ` is
regular (`isRegularPoint_torusPoint_iff`), so `χ(t_θ) ∉ singularCoeffs ι n`
(`charpolyCoeffs_mem_singularCoeffs_iff`) and `ρ_j(χ(t_θ)) → 1`.

*Integrability.* Let `F` be a real majorant of `f`, `S = Re SO_F ≥ 0` (so `SO_F = S`), and
`Θ_j = ρ_j` (as complex-valued functions), continuous with topological support disjoint from
`singularCoeffs ι n`. By `ellipticWeylFormula` applied to the test function `F` and `Θ_j`, the
function `h_j(θ) = ρ_j(χ(t_θ)) ‖V(θ)‖² S(θ) ≥ 0` is integrable on the box and
`∫_{G_ell} F · (ρ_j ∘ χ) dμG = (c / |W|) ∫_box h_j`. Since `0 ≤ F · (ρ_j ∘ χ) ≤ F`, the left side is
at most `A = ∫_G F dμG`, so `∫_box h_j ≤ (|W| / c) A` for every `j`. By
`tendsto_cutoff_mul_vandermonde_sq`, `h_j(θ) → T(θ) = ‖V(θ)‖² S(θ)` at every `θ`; Fatou's lemma
(`lintegral_liminf_le'`) bounds `∫⁻_box T` by `(|W| / c) A`, and `T`, an everywhere limit of
integrable functions, is a.e. strongly measurable on the box, hence integrable there. Applying
`ellipticWeylFormula` to `f` and `Θ_j` shows that `ρ_j(χ(t_θ)) ‖V(θ)‖² SO_f(θ)` is integrable on the
box; these functions converge everywhere to `‖V(θ)‖² SO_f(θ)`, which is therefore a.e. strongly
measurable on the box. Finally `‖V(θ)‖² ‖SO_f(θ)‖ ≤ T(θ)` at every `θ`: by
`norm_torusStableOrbital_le` when `V(θ) ≠ 0`, and trivially when `V(θ) = 0`.

*Schur coefficients.* Put `Θ_j = coeffCharacterConj μ · ρ_j`: continuous, with topological support
inside that of `ρ_j`, hence disjoint from `singularCoeffs ι n`. On the diagonal torus
`coeffCharacterConj μ (χ(t_θ)) = conj(χ_μ(t_θ)) = conj(s_μ(θ))` (`star_unitaryCharacter_eq`,
`unitaryCharacter_torusPoint`), so the box integrand of `ellipticWeylFormula` for `f` and `Θ_j` is
`ρ_j(χ(t_θ)) ‖V(θ)‖² SO_f(θ) conj(s_μ(θ))`, and the formula reads

`∫_{G_ell} f · ((coeffCharacterConj μ · ρ_j) ∘ χ) dμG = (c / |W|) ∫_box ρ_j(χ(t_θ)) ‖V(θ)‖² SO_f(θ) conj(s_μ(θ)) dθ`.

Let `j → ∞` on both sides by dominated convergence.

- *Box side.* `s_μ = coeffCharacter μ ∘ χ ∘ t` is continuous
  (`unitaryCharacter_eq_coeffCharacter`, `continuous_charpolyCoeffs_torusPoint`), hence bounded by
  some `B_s` on the box (which lies in the compact `[0, 2π]^{ι × Fin n}`). The integrands are
  dominated by `‖‖V‖² SO_f‖ B_s`, which is integrable by the first main result, and converge at
  every `θ` to `‖V(θ)‖² SO_f(θ) conj(s_μ(θ))` (`tendsto_cutoff_mul_vandermonde_sq`).
- *Group side.* The integrands on `G_ell` are dominated by `‖f · (coeffCharacterConj μ ∘ χ)‖`,
  which is continuous with compact support, and converge to `f · (coeffCharacterConj μ ∘ χ)` at
  every regular `g`, since then `χ(g) ∉ singularCoeffs ι n`. The non-regular points form a
  `μG`-null set (`measure_setOf_not_isRegularPoint`).

So `∫_{G_ell} f · (coeffCharacterConj μ ∘ χ) dμG = (c / |W|) ∫_box ‖V‖² SO_f conj(s_μ)`. By
`integral_eq_setIntegral_elliptic` (which uses `HasSmoothNonEllipticCoeffVanishing` and the
smoothness of `coeffCharacterConj μ`, `contDiff_coeffCharacterConj`), the left side equals
`∫_G f · conj(χ_μ) dμG = β_μ(f)`. Multiplying by `|W| / c` gives the formula.

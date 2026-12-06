# `χ`-weighted orbital integrals on the central quotient of `GL_n(F)`

Let `G = GL_n(F)`, let `Z` be its centre, and let `χ : Z →* ℂˣ`. Let `μZ` be a measure on `Z`,
`μ` a measure on `G / Z` and `h : G → ℂ`.

## Definitions

- `centralAverage χ μZ h y = ∫_Z χ(z) h(z y) dμZ(z)`.
- `centralOrbitalIntegral χ μZ μ h γ = ∫_{G/Z} centralAverage χ μZ h (g γ g⁻¹) dμ(gZ)`, written at
  the representative `g = Quotient.out q` of `q ∈ G / Z`. Unfolded, this is
  `∫_{G/Z} ∫_Z χ(z) h(z g γ g⁻¹) dμZ(z) dμ(gZ)`.

These definitions are derived, not taken verbatim from a source. `centralOrbitalIntegral` is the
left-hand side of `Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionStatement`,
with the same integrand and the same representatives. `centralAverage χ μZ h` is the function
`f_ω(g) = ∫ ω(z) f(zg) dz` of Henniart–Lemaire 2011, II.2.6, for `ω = χ` and `dz = μZ`
(see the Markdown page of that statement for the source and its conventions). The integrals are
Bochner integrals, so they are `0` where the integrand is not integrable. The results below that
do not use local constancy hold for arbitrary `h`.

## Results

Algebraic properties, for an arbitrary function `h`:

- `centralAverage_center_mul`: for a left-invariant `μZ`,
  `centralAverage (z₀ y) = χ(z₀)⁻¹ centralAverage y`. Substitute `z ↦ z₀ z` (left invariance;
  `integral_mul_left_eq_self`) and use that `z₀` is central.
- `centralAverage_biInvariant`: if `h` is bi-invariant under a subgroup `K`, then so is the
  central average, because `k₁ z = z k₁` for `z ∈ Z`.
- `exists_ne_zero_of_centralAverage_ne_zero`: if the central average is nonzero at `y`, then
  `h(z y) ≠ 0` for some `z ∈ Z`. Otherwise the integrand vanishes identically.
- `out_mk_conj`: `g γ g⁻¹` depends only on `gZ`, since the representative differs from `g` by a
  central factor.
- `centralOrbitalIntegral_center_mul`: for a left-invariant `μZ`, the orbital integral at
  `z₀ γ` is `χ(z₀)⁻¹` times its value at `γ`. This follows pointwise from
  `centralAverage_center_mul`, because `g (z₀ γ) g⁻¹ = z₀ (g γ g⁻¹)`.
- `centralOrbitalIntegral_conj`: for a right-invariant `μ` on `G / Z`, the orbital integral is
  invariant under conjugation. The integrand at `a γ a⁻¹` and `q` equals the integrand at `γ`
  and `q · aZ`, by `out_mk_conj`. Right invariance (`integral_mul_right_eq_self`) concludes.
- `exists_ne_zero_of_centralOrbitalIntegral_ne_zero`: if the orbital integral is nonzero at
  `γ`, then `h(z (x γ x⁻¹)) ≠ 0` for some `z ∈ Z` and `x ∈ G`.

Local constancy, over a nonarchimedean local field `F`:

- `exists_scalar_mul_mem_degreeWindow`: for `0 < n`, every `γ` has a scalar multiple `t γ` in the
  window `0 ≤ ord(det) < n` (`degreeWindow (determinantOrder F n) n 0`). Take `t = ϖ^m` for a
  uniformizer `ϖ`, with `m` the unique integer such that `ord(det γ) + m n ∈ [0, n)`.
- `centralOrbitalIntegral_eventually_eq`: let `F` have characteristic zero and `0 < n`. Let `μZ`
  be left-invariant, `G / Z` carry a Borel σ-algebra and `μ` be a Haar measure on it, and let `h`
  be a test function (`SchwartzBruhat G`). Then the orbital integral is constant on a
  neighbourhood of every regular elliptic `γ₀`.

## Proof of local constancy

The Borel σ-algebra on `G / Z` is `centralQuotientMeasurableSpace F n`, so the Library's results
on Haar measures of the central quotient apply.

1. The kernel `K₀` of `g ↦ ord(det g)` is an open subgroup. By
   `HarishChandraSchwartz.exists_isBiInvariant_schwartzBruhat`, `h` is bi-invariant under some
   compact open subgroup `K ≤ K₀`.
2. Let `W` be the open window `0 ≤ ord(det) < n`. It is stable under conjugation and under
   two-sided translation by `K`. Choose `t` with `γ₁ = t γ₀ ∈ W`. Then `γ₁` is regular elliptic
   (`isRegularElliptic_center_mul`).
3. `ellipticHeckeOrbitalLocalConstancy` (the theorem proving
   `EllipticHeckeOrbitalLocalConstancyStatement`) gives an open `U ∋ γ₁` with the following
   property: the orbital integral over `G / Z` of every compactly supported `K`-bi-invariant
   function is constant on `U`.
4. Let `f` be the central average of `h`, cut off to `W`. By step 1 and
   `centralAverage_biInvariant`, `f` is `K`-bi-invariant. It has compact support: if
   `f(y) ≠ 0`, then `y ∈ W` and `z y ∈ supp h` for some central `z = a`. Then
   `y = a⁻¹ (z y)` is a scalar multiple of an element of `supp h` that lies in `W`. By
   `exists_isCompact_scalar_of_mem_window`, these scalars lie in a compact set `B`. So `y` lies in
   the compact image of `B × supp h` under `(a, c) ↦ a c`.
5. For `x ∈ W`, every conjugate of `x` lies in `W`. So the orbital integral of `h` at `x` is the
   orbital integral of `f` at `x`. For any `y`, `centralOrbitalIntegral_center_mul` gives
   `Λ(y) = χ(t) Λ(t y)`, where `Λ` is the orbital integral of `h`. On the neighbourhood
   `{x : t x ∈ U ∩ W}` of `γ₀`, step 3 therefore gives `Λ(x) = χ(t) Λ_f(t x) = χ(t) Λ_f(γ₁) = Λ(γ₀)`,
   where `Λ_f` is the orbital integral of `f`.

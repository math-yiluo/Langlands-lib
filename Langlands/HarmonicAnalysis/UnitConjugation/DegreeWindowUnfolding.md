# Unfolding orbital integrals along a degree window

Let `A` be a topological ring, `Y ∈ A`, `C = conjugationCentralizer Y` the centralizer of `Y`
in `Aˣ`, and `ν` a measure on the coset space `C \ Aˣ` compatible (`IsCompatible`) with a measure
`μG` on `Aˣ` and a Haar measure `μC` on `C`. The orbital integral
`∫_{C \ Aˣ} f(g⁻¹ Y g) dν` cannot be unfolded directly into an integral over `Aˣ` when `C` is
not compact. This module unfolds it along a degree. Let `deg : Aˣ → ℤ` be a continuous
homomorphism with `deg(C) = h ℤ`, `h > 0`, and compact kernel `C₀ = C ∩ ker deg`. Then every
right coset `C g` meets the window `{deg ∈ [0, h)}` in exactly one coset of `C₀`. Assume moreover
that the orbit map `C g ↦ g⁻¹ Y g` (`orbitalPoint Y`) is a closed embedding and that `f` is
continuous with compact support. Then cutting `g ↦ f(g⁻¹ Y g)` down to the window yields a
compactly supported function on `Aˣ` whose average over `C` is `μC(C₀)` times the orbital
integrand. The degree hypotheses alone do not give compact support. For instance, for
`A = M₂(ℚ_p)`, `Y` generating the unramified quadratic extension, `deg` the valuation of the
determinant and `f = 1`, the centralizer has degree image `2ℤ` and compact degree-zero part, yet
the window contains `diag(p^k, p^{-k})` for every `k`, so the cut-off function has noncompact
support. Under the hypotheses above, the Weil integration formula gives

`μC(C₀) · ∫_{C \ Aˣ} f(g⁻¹ Y g) dν(C g) = ∫_{deg g ∈ [0, h)} f(g⁻¹ Y g) dμG(g)`.

In Lean the theorem allows any left- and right-invariant measure `μH` on `C`. The factor is the
real-valued measure `μH.real C₀` coerced to `ℂ`, and both integrals are total Bochner integrals,
which are `0` for non-integrable integrands. For a measure finite on compact sets, such as a Haar
measure, `μH(C₀)` is finite because `C₀` is compact, and the factor is the usual volume `μC(C₀)`.
If `μH(C₀) = ∞`, the real-valued convention makes the factor `0`.

The window `{deg ∈ [0, h)}` plays the role of a fundamental domain for the action of the
non-compact part `C / C₀ ≅ ℤ` of the centralizer. The module also contains the generic counting
and compactness lemmas used for the identity.

## Statements

All declarations are in the namespace `Langlands.HarmonicAnalysis.UnitConjugation`.

- `measure_eq_ncard_mul_of_fibres`: for a left-invariant measure `μ` on a group `G`, a measurable
  `P ⊆ G`, a map `Φ : G → α`, a finite set `A ⊆ α`, and a set `X ⊆ Φ⁻¹(A)` whose fibre
  `X ∩ Φ⁻¹{a}` is a left translate `g_a P` for each `a ∈ A`: `μ X = #A · μ P`.
- `exists_isCompact_leftQuotient_lift`: in a locally compact topological group `G` with a
  subgroup `H`, for every compact set `Q` of cosets `H g` there is a compact `Ω ⊆ G` such that
  every `g` with `H g ∈ Q` is `c ω` with `c ∈ H` and `ω ∈ Ω`.
- `degreeHom`, `deg_zpow`, `deg_inv`: a function `deg : G → ℤ` with
  `deg (a b) = deg a + deg b` as a homomorphism to `Multiplicative ℤ`, and
  `deg (g^k) = k deg g`, `deg g⁻¹ = -deg g`.
- `exists_eq_smul_setOf_deg_eq_zero`: if `deg` maps the subgroup `H` into `h ℤ` with `h > 0` and
  some `c₁ ∈ H` has degree `h`, then for every integer `a` the elements of `H` with degree in
  `[a, a + h)` form one left coset `c C₀` of `C₀ = {x ∈ H : deg x = 0}`.
- `exists_isCompact_window`: under the same hypotheses on `H`, with `deg` continuous, `G` locally
  compact and `C₀` compact, for every compact set `Q` of cosets `H g` and all integers `a, b`,
  the set of `g` with `H g ∈ Q` and `deg g ∈ [a, b]` lies in a compact set.
- `quotientAverage_indicator_window`: for a left and right invariant measure `μH` on `H`, a
  measurable `C₀`, and a left `H`-invariant `Φ : G → ℂ`, the average over `H` of `Φ` cut down to
  `deg ∈ [0, h)`, that is the total Bochner integral `∫ x, (cut-off Φ)(x g) dμH(x)`, is
  `H g ↦ (μH.real C₀ : ℂ) · Φ(g)`. Here `μH.real C₀` is the real-valued measure of `C₀`. It is
  the usual volume when `μH(C₀)` is finite. When `μH(C₀) = ∞` it is `0`, and the total integral
  is `0` as well: the integrand is the constant `Φ(g)` on a left translate of `C₀` and zero
  elsewhere, so it is identically zero when `Φ(g) = 0`, and when `Φ(g) ≠ 0` its norm has infinite
  integral, so the Bochner integral is `0` by convention.
- `measureReal_mul_integral_orbitalIntegrand`: the unfolding identity displayed above, for a
  continuous compactly supported `f : A → ℂ`, under the hypotheses that the orbit map
  `C g ↦ g⁻¹ Y g` (`orbitalPoint Y`) is a closed embedding, `Aˣ` is locally compact, `deg` is a
  continuous homomorphism with `deg(C) ⊆ h ℤ` attaining `h > 0` on `C`, and `C₀` is compact.

## Proofs

`measure_eq_ncard_mul_of_fibres` writes `X` as the disjoint union of its fibres over the finite
set `A` and uses `μ(g P) = μ P`.

`exists_isCompact_leftQuotient_lift`: choose for each coset `q` a compact neighbourhood `K_q`
of a representative; the projection is open, so the images of the `K_q` are neighbourhoods
covering `Q`, and finitely many of them suffice. `Ω` is the union of the corresponding `K_q`.

`exists_eq_smul_setOf_deg_eq_zero`: with `k = -⌊-a / h⌋` one has `a ≤ k h < a + h`; an element
`x ∈ H` of degree `h l` has degree in `[a, a + h)` exactly when `l = k`, that is when
`c₁^{-k} x ∈ C₀`.

`exists_isCompact_window`: take `Ω` from the lifting lemma and a bound `M` for `|deg|` on the
compact set `Ω` (its image in the discrete space `ℤ` is finite). If `g = c ω` with `c ∈ H`,
`ω ∈ Ω` and `deg g ∈ [a, b]`, then `deg c = h l` with `|l| ≤ N = M + |a| + |b|`, and
`g = c₁^l (c₁^{-l} c) ω` lies in the compact set `(⋃_{|k| ≤ N} c₁^k C₀) Ω`.

`quotientAverage_indicator_window`: for fixed `g`, `x ↦ (cut-off Φ)(x g)` is `Φ(g)` times the
indicator of `{x ∈ H : deg x ∈ [-deg g, -deg g + h)}`, which is a left translate of `C₀` and
has measure `μH(C₀)`. The Bochner integral of a constant times the indicator of a measurable set
is the constant times the real-valued measure (`integral_indicator_const`), which gives
`(μH.real C₀ : ℂ) · Φ(g)`.

`measureReal_mul_integral_orbitalIntegrand`: the cut-off function
`φ = 1_{deg ∈ [0, h)} · (g ↦ f(g⁻¹ Y g))` is continuous, since `{deg ∈ [0, h)}` is clopen. It
has compact support: its support lies in `{g : C g ∈ Q, deg g ∈ [0, h)}` with
`Q = orbitalPoint Y ⁻¹' tsupport f`, which is compact because the orbit map is a closed embedding,
and `exists_isCompact_window` applies. Its average over `C` is `(μH.real C₀ : ℂ)` times the
orbital integrand by `quotientAverage_indicator_window`, and the integration formula of the
compatible measure `ν` gives the identity.

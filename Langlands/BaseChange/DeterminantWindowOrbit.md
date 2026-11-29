# Determinant windows on centralizers and windowed orbital integrals

The module `Langlands.BaseChange.DeterminantWindowOrbit` proves the measure-theoretic facts about
the determinant window `determinantWindow F m` (module `Langlands.BaseChange.DeterminantWindow`)
that turn an integral over `GL_n(E)` of a windowed function on a (twisted) conjugacy class into
an orbital integral for compatible quotient measures. Throughout, `F` is a nonarchimedean local
field given by `[Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]`
and `E` is a field with `[Algebra F E]`; from the section on local constancy on, `E` is finite
over `F` with its module topology.

## The order defining the window

- `determinantNormOrder F x = ord_F (N_{E/F} (det x))` for `x ∈ GL_n(E)`, with
  `ord_F = (LocalFieldData.ofInstances F).ord`; `determinantWindow_eq_ite` rewrites the window
  as `if determinantNormOrder F x ∈ [0, m) then 1 else 0`.
- `determinantNormOrder_mul`, `_one`, `_inv`: the order is additive. The norm of a unit is a
  unit (`norm_determinant_ne_zero`), so `LocalFieldData.ord_mul` applies.
- `determinantNormOrder_conj`, `determinantNormOrder_entrywiseAut` and
  `determinantNormOrder_twistedConj`: the order, hence the window
  (`determinantWindow_conj`, `determinantWindow_twistedConj`), is invariant under conjugation
  and under twisted conjugation `y ↦ x⁻¹ y x^σ`, because `det(x^σ) = σ(det x)` and
  `N_{E/F} ∘ σ = N_{E/F}` (Mathlib's `Algebra.norm_eq_of_algEquiv`).
- `determinantNormOrder_self`: for `E = F` the order is `ord_F (det t)` (`Algebra.norm_self`).
- `determinantNormOrder_baseChange`: `ord_F N_{E/F}(det t) = [E : F] · ord_F (det t)` for
  `t ∈ GL_n(F)` (`Algebra.norm_algebraMap`, `LocalFieldData.ord_zpow`), and
  `determinantNormOrder_scalar`: a scalar matrix `z · 1 ∈ GL_n(F)` has order `n · ord_F z`.
- `isLocallyConstant_determinantNormOrder`: the order is locally constant on `GL_n(E)`, by the
  argument of `isLocallyConstant_determinantWindow`.

## Independence of the window volume

- `measure_order_window_eq`: let `μ` be a left-invariant measure on a group `H`, `o : H → ℤ`
  additive with measurable level sets, and `z ∈ H` with `o z = m`. Then
  `μ {o ∈ [j, j + m)} = μ {o ∈ [0, m)}` for every `j ∈ ℤ`. Proof: the windows for `j + 1` and
  `j` are the disjoint unions of `{o ∈ [j + 1, j + m)}` with `{o = j + m}` and `{o = j}`, and
  left translation by `z` carries `{o = j}` onto `{o = j + m}`; induction on `j`.
- `determinantWindow_mul_eq_indicator` and `integral_determinantWindow_mul_right`: for a
  subgroup `T` of `GL_n(E)` containing an element `z` of order `m` and a left-invariant `μ` on
  `T`, `∫_T b(t x) dμ(t) = ∫_T b(t) dμ(t)` for every `x ∈ GL_n(E)`, where
  `b = determinantWindow F m`: `t ↦ b(t x)` is the indicator of `{o ∈ [-o(x), -o(x) + m)}`.

## Weil formula for windowed orbital integrals

- `isClosed_twistedCentralizer`: a twisted centralizer for a continuous twist is closed.
- `integral_determinantWindow_orbit_eq`: let `θ` be a continuous twist of `GL_n(E)`,
  `T = twistedCentralizer θ δ` with a left- and right-invariant measure `μT`, `ν` a quotient
  measure compatible with `μG / μT` (`QuotientIntegration.IsCompatible`), `z ∈ T` of order `m`,
  and `c` continuous with `x ↦ b(x) c(x⁻¹ δ θ(x))` compactly supported. Then
  `∫ b(x) c(x⁻¹ δ θ(x)) dμG = (∫_T b dμT) · ∫ twistedOrbitFunction θ δ c dν`.
  Proof: the integrand is continuous (`b` is locally constant), so the integral formula of
  `IsCompatible` applies; its average over `T` at `x` is
  `c(x⁻¹ δ θ(x)) ∫_T b(t x) dμT(t) = c(x⁻¹ δ θ(x)) ∫_T b dμT`, because
  `t⁻¹ δ θ(t) = δ` for `t ∈ T` and by `integral_determinantWindow_mul_right`.
- `mul_twistedOrbitalIntegral_eq`: under the same hypotheses, for `φ = β · c` with `β`
  constant on the twisted conjugacy class of `δ`,
  `(∫_T b dμT) · twistedOrbitalIntegral θ δ ν φ = β(δ) · ∫ b(x) c(x⁻¹ δ θ(x)) dμG`.
- `integral_determinantWindow_subgroup_ne_zero`: for a closed subgroup `T`, a Haar measure on
  `T`, `m > 0`, and a compactly supported `g` with `g(t) ≠ 0` whenever `b(t) ≠ 0` (`t ∈ T`),
  the window volume `∫_T b` is nonzero: it is the measure of `{t : o(t) ∈ [0, m)}`, an open set
  containing `1` (so of positive measure) inside the compact set `T ∩ tsupport g` (so of
  finite measure).

## Centralizers and associated measures

- `baseChange_scalar`, `baseChange_scalar_mem_sigmaCentralizer`, `scalar_mem_glCentralizer`:
  base changes of scalars of `F` lie in every σ-centralizer and scalars lie in every
  centralizer.
- `uniformizerUnit F` is the uniformizer of `LocalFieldData.ofInstances F` as a unit, of order
  `1`; `determinantNormOrder_baseChange_scalar_uniformizer` (order `n [E : F]`) and
  `determinantNormOrder_scalar_uniformizer` (order `n`) give the elements `z` of the shift
  lemma.
- `determinantWindow_baseChange`: for `[E : F] = l > 0`, the window of length `n l` on
  `GL_n(E)` restricted to `GL_n(F)` is the window of length `n`.
- `continuous_baseChange_of_isModuleTopology`: `GL_n(F) → GL_n(E)` is continuous.
- `integral_determinantWindow_associated`: if `μδ` on the σ-centralizer `G^σ_δ(F)` and `μγ` on
  `G_γ(F)` are associated measures (`IsAssociatedMeasure`, Henniart–Lemaire 2011, I.2.5,
  printed p. 17: there is `x` with `x⁻¹ N(δ) x = γ` and the push-forwards of `μδ` by
  `t ↦ x⁻¹ t x` and of `μγ` by base change agree), then
  `∫ b_{nl} dμδ = ∫ b_n dμγ`. Proof: `b_{nl}(x⁻¹ t x) = b_{nl}(t)`, Mathlib's `integral_map`
  for both push-forwards, and `determinantWindow_baseChange`.

## Provenance

These are elementary measure-theoretic facts, derived for the window of
`Langlands.BaseChange.DeterminantWindow`; they implement the identities
`∫_Z b(z x) dz = μ_Z(O_F^×)` and the passage from integrals over `F^× \ G` to orbital integrals
in steps 2–4 of the proof sketch of
`Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingStatement`, without quotient
measures on `F^× \ G`.

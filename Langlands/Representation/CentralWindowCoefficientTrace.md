# Traces of window cut-offs of matrix coefficients

The module `Langlands.Representation.CentralWindowCoefficientTrace` computes the integrated action
and the character of a smooth representation at a matrix coefficient cut off to a set that
meets every coset of the centre in a set of the same measure.

## Setting

`G` is a locally profinite group (Hausdorff, locally compact, totally disconnected) with Borel
σ-algebra, `Z = Z(G)` its centre with a right invariant measure `η`, `μ` a Haar measure on `G`, and
`σ` a quotient measure on `Z \ G` compatible with `μ` and `η`
(`Langlands.QuotientIntegration.IsCompatible`, the Weil integral formula
`∫_{Z\G} ∫_Z φ(z g) dη dσ = ∫_G φ dμ` for continuous compactly supported `φ`). Its image
`σ' = (quotientInversion Z)_* σ` on `G ⧸ Z` is assumed inversion invariant. `π` is a smooth
representation with formal degree `d` for `σ'` (`IsCentralFormalDegree σ' π d`, module
`Langlands.BaseChange.CentralQuotientFormalDegree`).

## Results

- `eq_of_forall_smoothDual_apply_eq`: smooth linear forms separate the vectors of a smooth
  representation of a locally profinite group. This follows from
  `exists_smoothDual_apply_ne_zero_of_compact_cofinal` (module
  `Langlands.Representation.Unitary.SquareIntegrableProof`); compact open subgroups are cofinal
  by van Dantzig's theorem (`Langlands.Topology.LocallyProfiniteProof.vanDantzig`).
- `integratedAction_window_coefficient`: let `U ⊆ G` be measurable with
  `η {z ∈ Z | z g ∈ U} = κ` for every `g ∈ G`, and let `f` be a Schwartz–Bruhat function equal to
  `1_U(g) ℓ(π(g⁻¹) v)`. Then for every `u`,

  `π(f) u = κ d⁻¹ ℓ(u) v`.

- `distribution_window_coefficient`: under the same hypotheses with `π` admissible and `μ` left
  invariant, `π(f)` is the operator `u ↦ κ d⁻¹ ℓ(u) v` of rank at most one, so its trace is

  `tr π(f) = Character.distribution μ π _ f = κ d⁻¹ ℓ(v)`.

- `measure_setOf_window_eq`: let `H` be a group, `o : H → ℤ` a surjective homomorphism (written
  multiplicatively as `H →* Multiplicative ℤ`), `m > 0` and `j ∈ ℤ`. Then the set
  `{a | 0 ≤ m o(a) + j < m}` is the level set `o = -⌊j / m⌋`. This is a left translate of
  `ker o`, so every left invariant measure gives it the measure of `ker o`.

## Proof of the integrated action formula

By separation, it suffices to compare `L(π(f) u)` with `κ d⁻¹ ℓ(u) L(v)` for every smooth linear
form `L`. By `Hecke.integratedAction_dual`, `L(π(f) u) = ∫_G f(g) L(π(g) u) dμ`.

The formal degree gives a function `s` on `G ⧸ Z` with
`s(gZ) = Φ(g) := L(π(g) u) ℓ(π(g⁻¹) v)` and `∫ s dσ' = d⁻¹ ℓ(u) L(v)`. Since `s` is a function on
`G ⧸ Z`, `Φ` is invariant under the centre. The integrand `F(g) = f(g) L(π(g) u)` is continuous
with compact support. On a coset it equals `F(z g) = 1_U(z g) Φ(g)`, so its average over the
centre is

`∫_Z F(z g) dη(z) = η {z | z g ∈ U} Φ(g) = κ Φ(g)`.

The Weil formula (`IsCompatible.integral_formula`) and
`integral_descend_eq_integral_map_quotientInversion` (module
`Langlands.Analysis.Local.CentralQuotientOrbitalMeasure`) then give

`∫_G F dμ = κ ∫_{Z\G} Φ dσ = κ ∫_{G⧸Z} s dσ' = κ d⁻¹ ℓ(u) L(v)`.

For the trace, the finite-rank operator `π(f)` equals `FiniteRankEnd.rankOne (κ d⁻¹ ℓ) v`, whose
trace is `κ d⁻¹ ℓ(v)` (`FiniteRankEnd.trace_rankOne`).

## Origin

The computation is the usual one behind the trace of a pseudo-coefficient: the trace of
`π(f)` at a matrix coefficient `f` of a discrete series representation is the coefficient's value
at the identity divided by the formal degree (Schur orthogonality). Here the coefficient is cut
off to a window transversal to the centre, and `κ` records the measure of the window in each
central coset. Take `GL_n(F)` with the window `0 ≤ ord det g < n`, where a scalar `a` shifts
`ord det` by `n ord(a)`. Take the units of a central division algebra `D` with the window
`0 ≤ ord N(x) < [D : F]` of the order of the norm, where a scalar shifts the order by
`[D : F] ord(a)`. In both cases `measure_setOf_window_eq` shows that `κ` is the mass of `𝒪_Fˣ`
for the measure on `Fˣ` that induces `η`.

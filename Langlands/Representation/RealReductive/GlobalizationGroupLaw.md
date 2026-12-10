# The group law of the globalized operators

Module: `Langlands.Representation.RealReductive.GlobalizationGroupLaw`.

Setting. `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with
`K = R.maximalCompact`, `𝔤 = R.lieAlgebra = 𝔨₀ ⊕ 𝔭`. `(ρ, π)` is a `(𝔤_ℂ, K)`-module on `V`,
and `b : InvariantPositiveForm ρ`. `H` is the completion of `(V, b)`, and `kRep b` is the
unitary representation of `K` on `H`. `S : SkewSeries 𝔤 V H` is a skew series whose dense map
is the canonical embedding (`hι`), whose operators are `X ↦ π(1 ⊗ X)` (`hop`), and whose
bracket is the commutator of `𝔸` (`hbr`). `UnitaryCompletion.skewSeries` is such a series.
`S.Ug X` are its isometries for all `X ∈ 𝔤` (`Langlands.Representation.RealReductive.GlobalExponential`).

The module assigns to every `g ∈ G` an isometry `globalRep b S g` of `H` and proves that this is
a strongly continuous representation of `G` with `globalRep (exp X) = Ug X`. This is the
existence part of Harish-Chandra's unitary globalization (Wallach, *Real Reductive Groups I*,
Theorem 6.A.4.2, printed pp. 221–224), for `G` not necessarily connected. Wallach's `G` is
connected. He defines `π(g₁ ⋯ g_n) = π(g₁) ⋯ π(g_n)` for `gᵢ` near `1` or in `K`, and shows that
this is well defined by comparing such products with a Hilbert realization of an irreducible
module through projections onto finite sets of `K`-types (steps (5)–(6), p. 223). Here
`G = exp(𝔭) K` is used, and the group law is proved by uniqueness for a linear differential
equation.

## Part 1: generalities (namespace `Langlands.Analysis.OperatorExp`)

- `hasDerivAt_isometry_apply` (product rule for isometries): if `f` has derivative `f'` at `t`,
  `s ↦ A s (f t)` has derivative `a'` at `t`, and `s ↦ A s f'` is continuous at `t`, then
  `s ↦ A s (f s)` has derivative `A t f' + a'`. The proof splits
  `A s (f s) - A t (f t) = A s (f s - f t - (s-t) f') + (s-t) A s f' + (A s (f t) - A t (f t))`
  and uses `‖A s‖ ≤ 1`.
- `hasDerivAt_clm_apply`: a continuous complex-linear operator applied to a differentiable
  curve.

## Part 2: the Cartan decomposition (namespace `Langlands.RealReductive.GlobalizationGroupLaw`)

- `cartanHomeomorph R : K × 𝔭 ≃ₜ G`, `(k, X) ↦ k exp X` (from the Library's
  `cartanDecomposition`).
- `polarPart R g ∈ 𝔭` and `compactPart R g ∈ K`: the components of the left decomposition
  `g = exp (polarPart g) · compactPart g` (`exp_polarPart_mul`). They are obtained by applying
  the homeomorphism to `g⁻¹`.
- `polarPart_eq`: uniqueness, `exp Y · k = g` implies `polarPart g = Y` and
  `compactPart g = k`. Hence `polarPart_exp_mul` and `compactPart_exp_mul`. The maps are
  continuous (`continuous_polarPart`, `continuous_compactPart`).
- `logGram_mul_exp`: `log ((k exp X)† (k exp X)) = 2X` for `k ∈ K`, `X ∈ 𝔭`. `coe_polarPart`:
  `polarPart g = -½ log ((g⁻¹)† g⁻¹)`, with `R.logGram` from the Library module
  `CartanPolar`.
- `mul_exp`: `k exp X = exp (Ad(k) X) k`. `exp_neg_mul_exp`: `exp (-a) exp a = 1` in `𝔸`.

## Part 3: the globalized operators (namespace `Langlands.RealReductive.UnitaryCompletion`)

### Definitions

- `globalRep b S g = Ug (polarPart g) ∘ kRep b (compactPart g)` (`globalRep_apply`).
- `globalHom b S hGK hι hop hbr : G →* (H →L[ℂ] H)`, the bundled homomorphism
  (`globalHom_apply`).

### Main results

- `globalRep_exp_mul`: `globalRep (exp Y · k) = Ug Y ∘ kRep k` for `Y ∈ 𝔭`. Hence
  `globalRep_mul_compact` (`globalRep (g k) = globalRep g ∘ kRep k`), `globalRep_compact`
  (`globalRep k = kRep k`) and `globalRep_exp_polar`. All of these follow from uniqueness of
  the decomposition.
- `norm_globalRep_apply`: `globalRep g` is isometric. `continuous_globalRep`:
  `(g, x) ↦ globalRep g x` is jointly continuous, by `continuous_Ug`, `continuous_kRep` and
  continuity of the two components.
- `hasDerivAt_globalRep_exp_mul` (infinitesimal law at `exp Y`): for `Y ∈ 𝔭`, `Z ∈ 𝔤`,
  `u ∈ V`, the curve `r ↦ globalRep (exp Y exp (rZ)) (ι u)` has derivative
  `Ug Y (ι (π(1 ⊗ Z) u))` at `r = 0`.
- `hasDerivAt_globalRep_mul` (infinitesimal law at `g`): the curve
  `r ↦ globalRep (g exp (rZ)) (ι u)` has derivative `globalRep g (ι (π(1 ⊗ Z) u))` at `0`.
- `globalRep_mul_exp`: `globalRep (g exp Z) = globalRep g ∘ Ug Z`.
- `globalRep_one`, `globalRep_mul` (multiplicativity), `globalRep_exp`:
  `globalRep (exp X) = Ug X` for every `X ∈ 𝔤`.

### Proofs

- Infinitesimal law at `exp Y`. Write `g r = exp Y exp (rZ) = exp (W r) κ r` with
  `W r = polarPart (g r)` and `κ r = compactPart (g r)`. By `coe_polarPart`,
  `W r = -½ log ((g r)⁻¹† (g r)⁻¹)`. The Library's `exists_logGram_extension` makes this
  differentiable in `r`. For `r` near `0`, the near-diagonal law
  `GlobalExponential.eventually_Ug_eq` gives `Ug (W r) = Ug Y ∘ U (δ r)` with
  `δ r = log (exp(-Y) exp(W r))`. Then `κ r = exp(-δ r) exp(rZ)` is a differentiable curve in
  `K` through `1`. Its tangent vector `Z - δ'(0)` lies in `𝔨₀`, and the third axiom of
  `IsGKModule` differentiates `kRep (κ r) (ι u)` (finite-dimensional orbits, as in
  `KCompatibility`). Thus `globalRep (g r) (ι u) = Ug Y (U (δ r) (kRep (κ r) (ι u)))`. The
  product rule `hasDerivAt_isometry_apply` gives the derivative
  `Ug Y (ι (π(δ'(0)) u + π(Z - δ'(0)) u)) = Ug Y (ι (π(1 ⊗ Z) u))`.
- Infinitesimal law at `g = exp Y · k`. By `mul_exp`, `g exp (rZ) = exp Y exp (r Ad(k) Z) k`.
  So `globalRep (g exp (rZ)) (ι u) = globalRep (exp Y exp (r Ad(k) Z)) (ι (ρ k u))`. The law
  at `exp Y` and `ρ(k) π(Z) = π(Ad(k) Z) ρ(k)` give the claim.
- `globalRep_mul_exp`. For `u ∈ V` put
  `D(s) u = globalRep (g exp (sZ)) (ι u) - globalRep g (Ug (sZ) (ι u))`. The infinitesimal law
  at `g exp (sZ)` and `hasDerivAt_Ug_smul` give `D'(s) u = D(s) (π(1 ⊗ Z) u)`. Also
  `D(0) = 0` and `‖D(s) u‖ ≤ 2 ‖ι u‖`, so `OperatorExp.eq_zero_of_hasDerivAt_op_global` (with
  the factorial bound of `S`) gives `D(1) = 0`. Density of `ι(V)` extends the identity to `H`.
- `globalRep_mul`: write `h = exp Y' k'`. Then
  `globalRep (g h) = globalRep (g exp Y') ∘ kRep k' = globalRep g ∘ Ug Y' ∘ kRep k'`. The
  identity `globalRep_exp` is `globalRep_mul_exp` at `g = 1`.

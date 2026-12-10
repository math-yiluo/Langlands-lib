# Compact averages of covering intertwining integrals

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`, `P = M U`
and `Q = M' V` parabolic subgroups of `G`, `w` a rational point, and `jU`, `jV`
lifts of the adelic points of the unipotent radicals. The intertwining operator
of `Langlands.Covering.CentralCoverEisensteinSeries` is

\[
M(w,\lambda)\varphi(x)=m_Q(\pi x)^{-w\lambda}
\int_{(V(F)\cap wU(\mathbb A)w^{-1})\backslash V(\mathbb A)}
\varphi_\lambda(\sigma(w)^{-1}\,j_V(v)\,x)\,dv ,
\]

and for a compact subgroup `B ⊆ E` with a finite measure `ν` and a continuous
weight `a : B → ℂ` the right compact average of
`Langlands.Covering.CentralCoverCompactKernelAverage` is

\[
A_a h(x)=\int_B a(k)\,h(xk)\,d\nu(k).
\]

This module shows that, when `π(B) ⊆ K` for the Iwasawa maximal compact
subgroup `K`, the average `A_a` commutes with `M(w, λ)` wherever the
intertwining integrand has an integrable majorant, and that such a majorant also
makes `M(w, λ)φ(x)` continuous in `λ`. Combined with the majorant of
`exists_coverIntertwiningIntegrand_majorant`
(`Langlands.Covering.CentralCoverIntertwiningAbsoluteConvergence`), both hold
on one region of sufficiently regular parameters.
`Langlands.Covering.CentralCoverTorusIntertwiningAssembly` uses these
interchanges to deduce the continuation of the intertwining operator on smooth
sections from its continuation on their compact averages.

## Results

- `IsUnipotentLift.comp_inclusion_adelicPointsRange`: a lift `jV` of the
  unipotent image `parabolicUnipotentImage F q iV` restricts to a lift of the
  adelic points of the range of `iV ≫ q`. (The intertwining integral is formed
  with this restriction.)
- `continuous_intertwiningIntegrand_comp`: for continuous `φ` left invariant
  under `jU`, and a continuous map `g : T → E`, the function
  `(t, y) ↦ intertwiningIntegrand … φ λ (g t) y` is jointly continuous on
  `T × ((V(F) ∩ wU(𝔸)w⁻¹) \ V(𝔸))`.
- `coverRightCompactKernelAverage_intertwiningIntegral`: if `π(B) ⊆ K` and an
  integrable `b` bounds the integrand at all points `x k`, `k ∈ B`, then
  `A_a` of the intertwining integral at `x` equals the intertwining integral
  of `A_a φ` at `x`.
- `continuousAt_intertwiningIntegral`: if an integrable `b` bounds the
  integrand at `x` for all parameters `e s` with `s` in a neighbourhood `Λ`
  of `s₀` (for a linear coordinate system `e : ℂⁿ ≃ X`), then
  `s ↦ intertwiningIntegral … φ (e s) x` is continuous at `s₀`.
- `coverRightCompactKernelAverage_intertwiningOperator`: the statement of
  `coverRightCompactKernelAverage_intertwiningIntegral` for the operator
  `intertwiningOperator`, which also carries the height factor
  `m_Q(π x)^{-wλ}`.
- `exists_regular_compactAverage_intertwiningOperator`: for continuous `φ`,
  left invariant under `parabolicCoverSubgroup σ iU l jU` and of moderate
  growth, there is `R` such that for every parameter `λ` regular for `R`
  (`ParabolicRootPresentation.IsRegularParameter`) and every compact
  `B ⊆ E` with `π(B) ⊆ K`, finite `ν` and weight `a`,
  `A_a (M(w, λ) φ) = M(w, λ) (A_a φ)`; and for every linear coordinate
  system `e` and point `x`, `s ↦ M(w, e s) φ (x)` is continuous on the
  regular set `{s | e s regular for R}`.

## Proofs

- `continuous_intertwiningIntegrand_comp`: the map
  `id × mk : T × V(𝔸) → T × (Γ \ V(𝔸))` is an open quotient map, so it
  suffices to check continuity upstairs. There the integrand is
  `φ_λ(σ(w)⁻¹ jV(v) g(t))` (`coverIntertwiningIntegrand_mk` of
  `Langlands.Covering.CentralCoverIntertwiningRadicalInvariance`), and the
  twist `φ_λ = φ · m_P(π ·)^λ` is continuous by
  `IsIwasawaCompact.continuous_heightPower`
  (`Langlands.Global.EisensteinConstantTerm.Height`) and continuity of the
  covering map.
- `coverRightCompactKernelAverage_intertwiningIntegral`: the space
  `Γ \ V(𝔸)` carries the Borel structure of a quotient by a discrete subgroup
  (`LeftCosetSpace.discreteQuotientBorelSpace` of
  `Langlands.Global.LeftCosetWeilMeasure`, discreteness by
  `isDiscrete_intertwiningRationalSubgroup` of
  `Langlands.Global.AdelicIntertwiningOperator`) and the intertwining measure
  is s-finite. The function `(k, y) ↦ a(k) · integrand(x k, y)` is continuous
  by the previous lemma and bounded by `‖a(k)‖ b(y)`, which is integrable for
  `ν × dv` since `B` is compact. Fubini (`integral_integral_swap`) exchanges
  the two integrals; the inner `B`-integral is then the compact average of the
  twisted function, which is the twist of the compact average because
  `π(B) ⊆ K` leaves the Iwasawa height unchanged
  (`coverRightCompactKernelAverage_parameterTwist` of
  `Langlands.Covering.CentralCoverEisensteinCompactAverage`).
- `continuousAt_intertwiningIntegral`: dominated convergence
  (`continuousAt_of_dominated`): the integrand is measurable in `y` for each
  parameter, bounded by `b` for parameters near `s₀`, and for each `y`
  continuous in `s` because `s ↦ m_P(·)^{e s}` is holomorphic
  (`IsIwasawaCompact.differentiable_heightPower` of
  `Langlands.Global.AdelicTwistedConvolution`).
- `coverRightCompactKernelAverage_intertwiningOperator`: the height factor
  `m_Q(π(x k))^{-wλ}` equals `m_Q(π x)^{-wλ}` for `k ∈ B`, since
  `π(k) ∈ K` (`IsIwasawaCompact.height_mul_right` of
  `Langlands.Global.AdelicIwasawaHeight`); it comes out of the average, and
  the remaining integral is the previous interchange.
- `exists_regular_compactAverage_intertwiningOperator`: take `R` from
  `exists_coverIntertwiningIntegrand_majorant`. For a regular `λ`, choose
  linear coordinates `e` (`exists_complexParameterEquiv` of
  `Langlands.Global.EisensteinConstantTerm.Height`) and apply the majorant to
  the compact set `x B` and the single parameter `e⁻¹ λ`; then the interchange
  above applies at each `x`. For continuity at a regular `s₀`, the regular
  set is open (`isOpen_setOf_isRegularParameter` of
  `Langlands.Global.AdelicEisensteinContinuationReduction`), so a closed ball
  around `s₀` consists of regular parameters; the majorant for the point `x`
  and this ball gives continuity of the intertwining integral, and the height
  factor is holomorphic in `s`.

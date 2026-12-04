# Linear curves through the congruence points of the restricted unitary lattice models

Let `L / K` be a ramified separable quadratic extension, `O` the valuation ring of `K`,
and `A → O` a finite projective extension of local domains with fraction fields `F → K`.
For real depths `r, s`, the lattice model `X_{r,s}` of the unitary parameter group of
`L / K` (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), (C.4.1)–(C.4.2))
has a lattice chart with integral coordinates `(α, β) ∈ O² × O`. Its canonical Weil
restriction `R_{O/A} X_{r,s}` is `canonicalWeilLatticeModel`.

- `first_fieldPoint_mul`, `second_fieldPoint_mul`: multiplying both field coordinates
  `(α, β)` of a chart point by `c` turns its unitary parameter `(u₀, z₀ + λ u₀ σ(u₀))`
  into `(c u₀, c z₀ + c² λ u₀ σ(u₀))`. Here `z₀ = β f` for the trace-zero generator `f`
  of the chart, `λ` is the trace-one element of the chart and `σ` is the conjugation
  of `L / K`. Only the second coordinate has a quadratic term.
- `canonicalWeilRationalPointsEquiv_latticeModel_integralPointMap`: the coordinate
  formula for the integral points of the canonical restricted chart model, restated
  for `canonicalWeilLatticeModel`.
- `canonicalWeilLatticeModel_integralPointMap_smul`: the integral point with
  coordinates `(b α, b β)`, for `b ∈ A`, is the unitary parameter of the field
  coordinates of `(α, β)` multiplied by the image of `b`.
- `exists_linearCurve_of_mem_congruenceKernelAt`: suppose `𝔪_A^n O = b O`. A point `y`
  of the `n`-th congruence kernel has integral coordinates `(b α, b β)`, by the
  coordinate description of the congruence kernel. The linear curve `w` with
  coordinates `(c α, c β)` over `A[X]` (`IntegralChart.linearCurve`) passes through `y`
  at `c = b`. Its value at `ε` is an integral tangent `Y` at the identity. Its value at
  every `c ∈ A` is the integral point with unitary parameter
  `(c u₀, c z₀ + c² λ u₀ σ(u₀))`, by the two preceding results.

The module `Langlands.Geometry.Building.KPMoyPrasadUnitaryCongruence` uses these curves
to compute representatives of the congruence comparison of Kaletha–Prasad,
Proposition A.5.19, for the unitary root groups of §C.4.

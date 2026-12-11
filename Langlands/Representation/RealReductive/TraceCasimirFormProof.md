# The trace form is a Casimir form: proof

Module `Langlands.Representation.RealReductive.TraceCasimirFormProof`, namespace
`Langlands.RealReductive`. It proves `TraceCasimirFormStatement` (module
`Langlands.Representation.RealReductive.TraceCasimirFormStatement`) by constructing the Casimir
form.

Notation: `R : RealReductiveGroup 𝔸 G`, `†` = `R.dagger`, `𝔤 = R.lieAlgebra`, and
`β(x, y) = Tr(L_{x y}) + Tr(L_{y† x†})` = `involutionInvariantForm R.dagger x y` for `x, y ∈ 𝔸`.

## Declarations

- `RealReductiveGroup.traceInvariantBilinForm R : LinearMap.BilinForm ℝ R.lieAlgebra`: `β`
  restricted to `𝔤`, built with `LinearMap.mk₂`. Additivity in each argument follows from the
  additivity of `†`, of multiplication and of the trace; homogeneity from `(c x)† = c x†` and the
  linearity of the trace. `traceInvariantBilinForm_apply` (simp) unfolds it.
- `RealReductiveGroup.involutionInvariantForm_conj R u x y`: for every unit `u ∈ 𝔸ˣ`,
  `β(u x u⁻¹, u y u⁻¹) = β(x, y)`. First term: `u x u⁻¹ u y u⁻¹ = u (x y u⁻¹)`, and
  `Tr(L_{a b}) = Tr(L_{b a})` (`regularTrace_mul_swap`) turns `Tr(L_{u (x y u⁻¹)})` into
  `Tr(L_{x y u⁻¹ u}) = Tr(L_{x y})`. Second term: `†` reverses products, so with `a = u†` and
  `b = (u⁻¹)†` the product `(u y u⁻¹)† (u x u⁻¹)†` is `b (y† a) b (x† a)`; since
  `a b = (u⁻¹ u)† = 1` this is `b (y† x† a)`, and the trace property turns its trace into
  `Tr(L_{y† x† a b}) = Tr(L_{y† x†})`.
- `RealReductiveGroup.traceCasimirForm R : R.CasimirForm`, with form `traceInvariantBilinForm`:
  - symmetry: `involutionInvariantForm_comm`;
  - `Ad(G)`-invariance: `Ad(g) X = g X g⁻¹` in `𝔸` (`coe_adjoint_apply`, with `g` seen as the
    unit `R.toUnits g`), then `involutionInvariantForm_conj`;
  - negative definite on `𝔨₀`: for `X ∈ R.realKAlgebra`, `X† = −X` (`mem_realKAlgebra`), so the
    symmetrized trace form `involutionTraceForm R.dagger X X = Tr(L_{X† X}) + Tr(L_{X† X})`
    equals `−β(X, X)` (`involutionTraceForm_eq_mul_invariantForm` with `s = −1`); it is positive
    for `X ≠ 0` because `†` is a positive involution (`involutionTraceForm_self_pos` with
    `R.dagger_isPositive`), so `β(X, X) < 0`;
  - positive definite on `𝔭`: for `X ∈ R.pSpace`, `X† = X` (`mem_pSpace`), and the same two
    lemmas with `s = 1` give `β(X, X) = involutionTraceForm R.dagger X X > 0`.
  `traceCasimirForm_form_apply` (simp): its form at `X, Y` is `β(X, Y)`.
- `traceCasimirForm_spec R : TraceCasimirFormStatement R`: the witness `R.traceCasimirForm`, with
  `traceCasimirForm_form_apply`.

## Sources

The argument is the standard one for the trace form of a linear reductive group (A. W. Knapp,
*Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, §VII.2), with the trace of the
left multiplication `L_X` on `𝔸` in place of the matrix trace. The lemmas used are in the modules
`Langlands.Representation.RealReductive.CasimirElement` (`regularTrace_mul_swap`,
`involutionInvariantForm_comm`, `involutionTraceForm_eq_mul_invariantForm`),
`Langlands.Representation.RealReductive.PolarFactors` (`involutionTraceForm_self_pos`),
`Langlands.Representation.RealReductive.InnerType` (`coe_adjoint_apply`) and
`Langlands.Representation.RealReductive.LieAlgebra` (`mem_realKAlgebra`, `mem_pSpace`).

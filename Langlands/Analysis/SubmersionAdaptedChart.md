# Adapted charts for submersions with a section

The module `Langlands.Analysis.SubmersionAdaptedChart` builds, for a map with a section, a
chart of the source in which the map becomes the first projection and the section becomes the
zero section. It is the inverse function theorem in the form "a submersion is locally a
projection", together with a normalisation of the section. In the application, `f` is a chart
expression of the structure map of an abelian family and `σ` a chart expression of its zero
section, so that the fibres become the slices `{s} × K` and the zero section becomes `s ↦ (s, 0)`.

## Hypotheses

`E` and `F` are complex normed spaces. The structure `SectionedSubmersion f σ s₀` for
`f : E → F`, `σ : F → E` and `s₀ : F` records:

- `f` is `C²` at `σ s₀` and `σ` is `C²` at `s₀`;
- `f (σ s) = s` for all `s` near `s₀`.

No surjectivity assumption on the derivative is needed: it follows from the section
(`fderiv_comp_fderiv`: `Df ∘ Dσ = id`, where `Df` is the derivative of `f` at `σ s₀` and `Dσ`
that of `σ` at `s₀`).

## Construction

- `fiberSpace f σ s₀` is the kernel `K` of `Df`, a complex subspace of `E`.
- `projection` is the projection `x ↦ x - Dσ (Df x)` of `E` onto `K` along the image of `Dσ`;
  `projection_fderiv_section` and `projection_fiber` show that it kills the image of `Dσ` and is
  the identity on `K`.
- `toChart h z = (f z, P (z - σ (f z)))` with `P` this projection. `contDiffAt_toChart_of`:
  it is `C²` at every `z` where `f` is `C²` at `z` and `σ` is `C²` at `f z`; in particular
  `contDiffAt_toChart`: it is `C²` at `σ s₀` (using `map_section_center`: `f (σ s₀) = s₀`).
- `chartDeriv` is the derivative `x ↦ (Df x, P x)` of `toChart h` at `σ s₀`
  (`hasFDerivAt_toChart`), as a continuous linear equivalence `E ≃ F × K`; its inverse is
  `(s, k) ↦ Dσ s + k`.
- `chart` is the open partial homeomorphism given by Mathlib's inverse function theorem
  (`ContDiffAt.toOpenPartialHomeomorph`) applied to `toChart h`; it needs `E` complete.

## Results

- `chart_apply_fst`: the first coordinate of `chart z` is `f z`.
- `toChart_section`, `chart_center`: if `f (σ s) = s` then the section point `σ s` has
  coordinates `(s, 0)`; in particular `σ s₀ ↦ (s₀, 0)`.
- `center_mem_source`, `center_mem_target`, `chart_symm_center`, and their neighbourhood forms
  `eventually_mem_source`, `eventually_mem_target`.
- `contDiffAt_chart_symm`: the inverse chart is `C²` at `(s₀, 0)` (Mathlib's
  `OpenPartialHomeomorph.contDiffAt_symm`).
- `eventually_map_chart_symm`: near `(s₀, 0)`, `f (chart.symm (s, a)) = s`, so the chart
  straightens the fibres of `f`.
- `eventually_chart_symm_zero`: near `s₀`, `chart.symm (s, 0) = σ s`.
- `eventually_chart_symm_chart`, `eventually_chart_chart_symm`: the two compositions are the
  identity near the centres.
- `continuousAt_chart`, `continuousAt_chart_symm`, and `eventually_contDiffAt_chart`: the chart
  is `C²` near `σ s₀` whenever `f` is `C²` near `σ s₀` and `σ` is `C²` near `s₀`.

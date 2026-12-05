# Matching cutoff coefficients of a supercuspidal Jacquet–Langlands pair, with their traces

The module `Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof` proves
the theorem `Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace`, whose type
is `SupercuspidalCoefficientDivisionMatchingTraceStatement` (module
`Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement`), with its
three universe parameters free.

In words: let `F` be a nonarchimedean local field of characteristic zero, `D` a finite-dimensional
central division algebra over `F` with its module topology, `n > 0`, `G = GL_n(F)`, `μ` a Haar
measure on `G` and `ν` a Haar measure on `Dˣ`. Let `π` (on `V`) and `τ` (on `W`) form a local
Jacquet–Langlands pair, with `π` square-integrable and supercuspidal. Then there is one complex
number `a ≠ 0` with the following property. Whenever `ℓ(v) = k(w)`, let `f` be the determinant
cutoff of `g ↦ ℓ(π(g⁻¹) v)` and `f' = a · f_D`, where `f_D` is the norm-order cutoff of
`x ↦ k(τ(x⁻¹) w)`. Then `f` has vanishing constant terms, `f` and `f'` match, and

`tr π(f) = (-1)^(n-1) tr τ(f')`.

## Structure

The module repeats the proof of `supercuspidalCoefficientDivisionMatching` (module
`Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingProof`) with the same
private helper lemmas, and adds the trace identity as a third clause. That theorem's statement
only says that a rescaling exists. The trace identity needs its explicit value, so the argument is
repeated rather than invoked. See `SupercuspidalCoefficientDivisionMatchingProof.md` for the
matching part. In brief:

- one Haar measure `η` on `Fˣ` is pushed to the two centres `Z_G ≅ Fˣ ≅ Z_D` (module
  `Langlands.JacquetLanglands.ScalarCenters`), giving compatible quotient measures `σ_G`, `σ_D`
  and Haar measures `μ_Q`, `ν_Q` on `G ⧸ Z_G`, `Dˣ ⧸ Z_D`;
- `d` is the formal degree of `π` for `μ_Q`, `M = ν_Q(Dˣ ⧸ Z_D)` and `N = dim W`;
- the rescaling is `a = M⁻¹ · N · d⁻¹ · (-1)^(n-1)`;
- vanishing of the constant terms and the matching are proved exactly as in
  `supercuspidalCoefficientDivisionMatching`.

## The traces

1. *Formal degree of `τ`.* `Dˣ ⧸ Z_D` is compact and `W` is finite-dimensional, so
   `Langlands.Representation.isCentralFormalDegree_of_compactSpace` (module
   `Langlands.Representation.CompactCentralFormalDegree`) shows that `N / M` is the formal degree
   of `τ` for `ν_Q`.
2. *The window masses.* Let `κ = η(𝒪_Fˣ)`, the `η`-measure of `{a ∈ Fˣ | ord(a) = 0}`. A scalar
   `a` shifts `ord det` by `n ord(a)` (`determinantOrder_scalar_mul`, module
   `Langlands.BaseChange.CentralQuotientWindowMeasure`). It shifts `DivisionCutoff.ord` by
   `[D : F] ord(a)` (`DivisionCutoff.ord_scalar`). So for every `g ∈ G` the set of central `z`
   with `z g` in the window `0 ≤ ord det < n` corresponds to
   `{a | 0 ≤ n ord(a) + ord det g < n}`. For every `x ∈ Dˣ`, the set of central `z` with `z x` in
   the window `0 ≤ DivisionCutoff.ord < [D : F]` corresponds to the analogous set with `[D : F]`.
   By `Langlands.Representation.measure_setOf_window_eq` (module
   `Langlands.Representation.CentralWindowCoefficientTrace`), applied to the surjective order
   `Plancherel.fieldOrderUnits F`, both sets have `η`-measure `κ`. The two windows are open,
   hence measurable.
3. *The two characters.* `Langlands.Representation.distribution_window_coefficient` (module
   `Langlands.Representation.CentralWindowCoefficientTrace`) gives

   `tr π(f) = κ d⁻¹ ℓ(v)`   and   `tr τ(f_D) = κ (N / M)⁻¹ k(w)`.

   By linearity of the character, `tr τ(f') = a κ (M / N) k(w) = (-1)^(n-1) κ d⁻¹ k(w)`.
4. *The relation.* With `ℓ(v) = k(w)` and `((-1)^(n-1))² = 1`,
   `(-1)^(n-1) tr τ(f') = κ d⁻¹ ℓ(v) = tr π(f)`.

## Source

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*,
Hermann, 1984, §B.2.a, printed p. 83: the correspondence is characterized by
`(-1)^m trace π'(φ') = (-1)^n trace π(φ)` for matching `φ`, `φ'`. The proof here establishes
this identity directly for the two cutoff coefficients from the formal degrees, without using the
character relation beyond the matching step.

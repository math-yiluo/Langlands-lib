# Haar measure of `GL_N(F)` in Iwasawa coordinates of a Weyl-conjugated parabolic

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.WeylParabolicIwasawa`.

- `lintegral_compactHaar_conj`: conjugation by an element of `K` preserves `compactHaar N`.
- `lintegral_weyl_parabolic`: let `μT` be a σ-finite Haar measure on `Fˣ`, `μ` an additive Haar
  measure on `F`, and `μG` a right invariant Haar measure on `GL_N(F)` satisfying the parabolic
  formula of `ParabolicIwasawa.exists_lintegral_parabolic` (for these `μT`, `μ`) with a constant
  `c ≥ 0` for every shape. Then for every `B`, `σ` and measurable `f ≥ 0`,
  `∫⁻ f dμG = c ∫⁻_M ∫⁻_x ∫⁻_K f(ι_B(m) · w⁻¹ u_{σB}(x) w · k)`, `w = w_σ`, with the product of
  the measures `borelHaar μT μ` of the blocks of `B` on `M`, `μ` on each radical coordinate of
  `σB` and `compactHaar N` on `K`: the Iwasawa formula of the parabolic `w⁻¹ P_{σB} w`, which
  has the Levi of `B`, with the same constant.

The proof applies the formula for `σB` to `g ↦ f(w⁻¹ g w)` (invariant integral since `μG` is
bi-invariant), moves `w` through `K` (`lintegral_compactHaar_conj`, `w ∈ K`), replaces the Levi
of `σB` by that of `B` through the block reindexing, which preserves the product of the measures
`borelHaar`, and uses `w ι_B(m) w⁻¹ = ι_{σB}(i ↦ m_{σ⁻¹ i})`
(`weylRepresentative_conj_leviEmbedding`, from the published module
`Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationMeasure`).

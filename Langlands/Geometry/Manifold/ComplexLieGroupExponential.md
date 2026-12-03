# The exponential of a commutative complex Lie group

Let `E` be a complex normed space and `G` a commutative group with a complex
analytic Lie group structure `LieGroup 𝓘(ℂ, E) ω G` modelled on `E`.

- `contMDiff_real_of_complex` restricts scalars in the charts of a complex
  analytic map with complete target model to obtain real smoothness.
  `realLieGroup_of_complex` gives the real smooth Lie group structure on `G`
  with its original atlas when `E` is complete.
- `exists_complexOneParameterSubgroup v` assumes `E` is complete and constructs
  a complex analytic homomorphism `γ : ℂ → G` whose derivative at zero in the
  chart at `1` is `v`. The real one-parameter subgroups of the Library's
  `exists_oneParameterSubgroup_hasDerivAt` in the directions `v` and `I • v`
  give the real smooth homomorphism `(s, t) ↦ α s * β t` of `ℝ × ℝ`. Its chart
  derivative at zero is complex linear in `s + i t`. Translations make
  `γ (s + i t) = α s * β t` complex differentiable everywhere. Mathlib's Cauchy
  integral theory then gives analyticity of the curve in the target charts.
- `exists_complexLieGroupExponential` takes `E = Fin d → ℂ` and forms the
  analytic homomorphism `x ↦ ∏ i, γ i (x i)` from the one-parameter subgroups
  along the coordinate axes. The derivative in the identity chart at zero is
  the identity, so the inverse function theorem gives agreement with an open
  partial homeomorphism near zero.
- `complexLieGroupHom_ext` shows that two homomorphisms `Multiplicative F →* G`
  with the same manifold derivative at zero are equal. The quotient `f / g`
  has the same derivative at zero as `f / f`, and translations give zero
  derivative everywhere. In the identity chart this makes `f / g` constant on
  a ball about zero. Its kernel is then an open and closed subgroup of the
  connected space `F`.

This construction supplies the Lie-group exponential used in the description
of complex abelian varieties in J. S. Milne, *Introduction to Shimura
Varieties*, §6, printed p. 319 (PDF p. 331), before Theorem 6.8. It combines
the Library's real one-parameter subgroup theorem with Mathlib's theory of
complex differentiable curves and the inverse function theorem. Literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.

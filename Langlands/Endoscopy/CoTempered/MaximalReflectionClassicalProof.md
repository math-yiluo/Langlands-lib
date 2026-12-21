# The maximal reflection with the classical maximal normalizer

Module `Langlands.Endoscopy.CoTempered.MaximalReflectionClassicalProof`, namespace
`Langlands.Endoscopy.CoTempered.MaximalReflection`.

## What the module proves

* `of_general (h : MaximalReflectionGeneral.MaximalReflectionGeneralStatement.{u, v}) :
  MaximalReflectionStatement.{u, v}`.
  `MaximalReflectionStatement` (module `Langlands.Endoscopy.CoTempered.MaximalReflection`)
  concerns the normalized reflection `R(s) = r(s)⁻¹ J(s)` used in AGIKMS,
  Theorem 6.5.1, Step 4, in the maximal case. For a classical maximal step `x`,
  the normalizer is `r(s) = (x.step 1 one_ne_zero).normalizer s`.
  `MaximalReflectionGeneralStatement`
  (module `Langlands.Endoscopy.CoTempered.MaximalReflectionGeneral`) is the same
  assertion for an arbitrary scalar normalizer `r`.
* `maximalReflection : MaximalReflectionStatement.{u, v}`, obtained as
  `of_general maximalReflectionGeneral`, where `maximalReflectionGeneral` is the proof
  of the general statement in `Langlands.Endoscopy.CoTempered.MaximalReflectionProof`.

Both statements retain the Arthur–Mok hypotheses. The operators `e(s) R(s)` and
`R'(s)` are assumed to be mutual inverses on a punctured neighborhood of zero
and adjoint on its imaginary axis. The comparison scalar `e` is analytic at zero
with `e(0) ≠ 0`. Under these and the other hypotheses of the statements, the
coefficients of `R` and `R'` on flat families in the compact model are analytic at
zero. The map `R(0)` is bijective, and `e(0) R(0)` preserves the compact pairing
and has inverse `R'(0)`.

## The proof

The two statements have the same binders and hypotheses, except that
`MaximalReflectionStatement` takes a classical maximal step `x` where
`MaximalReflectionGeneralStatement` takes a normalizer function `r : ℂ → ℂ`, and in
the hypothesis `Normalized K w π μ r R S A` the general `r` is replaced by
`fun s => (x.step 1 one_ne_zero).normalizer s`. The proof of `of_general` introduces
the data through `R'` and applies `h`. Lean infers the argument `r` from the
expected `Normalized` hypothesis. All remaining hypotheses and the conclusion
match directly.

## Sources

* H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local
  intertwining relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3 (AGIKMS). Section 1.7, printed pp. 23–25, defines the
  normalized operator and its scalar factor. The proof of Theorem 6.5.1 introduces
  the twist in Step 3, pp. 115–116, and uses the value of the reflection at zero
  in Step 4, pp. 116–117.
  The source is `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

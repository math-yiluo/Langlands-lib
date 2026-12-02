# Morphisms from Hilbert schemes of a curve to abelian varieties are constant on linear systems: proof

`Langlands.AbelianScheme.curveHilbertLinearEquivalence` proves
`Langlands.AbelianScheme.CurveHilbertLinearEquivalenceStatement`. Let
`c : C ⟶ Spec k` be a smooth proper geometrically connected curve over a
field, `H` a scheme representing `Hilb^d_{C/k}`, `B` an abelian variety over
`k`, `Y` a `k`-scheme and `s : H ×_k Y ⟶ B` a morphism over `k`. Let `K` be an
algebraically closed field over `k`. If `D = Σᵢ [xᵢ]` and `D' = Σᵢ [x'ᵢ]` are
linearly equivalent split divisors of degree `d` on `C_K`, then
`s(D, y) = s(D', y)` for every `K`-point `y` of `Y`.

The theorem combines two results of the Library:

- `Langlands.AbelianScheme.CurveHilbertPencil.curveHilbertLinearEquivalence_of_projectiveLineAbelianConstant`
  (module `Langlands.AbelianScheme.CurveHilbertLinearEquivalenceReduction`)
  derives the statement from
  `Langlands.AbelianScheme.ProjectiveLineAbelianConstantStatement`. Linearly
  equivalent divisors `D ≠ D'` span a pencil, which is a morphism
  `ℙ¹_K ⟶ H` through `D` and `D'` (module
  `Langlands.AbelianScheme.CurveHilbertPencil` and the gluing lemma of
  `Langlands.AbelianScheme.ProjectiveLineChartGluing`). Its composite with `s`
  and `y` is a morphism from `ℙ¹_K` to an abelian variety.
- `Langlands.AbelianScheme.projectiveLineAbelianConstant` (module
  `Langlands.AbelianScheme.ProjectiveLineAbelianConstant`) proves
  `Langlands.AbelianScheme.ProjectiveLineAbelianConstantStatement`: every
  morphism from `ℙ¹_K` to an abelian variety over `K` is constant. The proof
  uses the translations of `ℙ¹` from
  `Langlands.AbelianScheme.ProjectiveLineTranslation`, the rigidity lemma and
  density of the affine chart.

The proof term applies the first theorem to the second. The mathematical
route is that of the Markdown page of the statement: J. S. Milne,
*Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), Remark 5.6(c) and
Exercise 3.14, together with J. S. Milne, *Abelian varieties* (registered as
`milne-abelian-varieties-1986-author-2022`), Corollary 3.8. The proof of the
latter in the Library uses rigidity and translations instead of Milne's
argument with the additive and multiplicative groups.

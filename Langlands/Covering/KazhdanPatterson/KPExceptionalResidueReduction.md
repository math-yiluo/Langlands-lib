# The residues at an exceptional point from a holomorphic normalization

This module derives the residue properties of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, p. 113) at one
exceptional quasicharacter \(\omega\) from two analytic inputs:

- the equivariance of normalized limits of the continued Eisenstein series,
  `KPEisensteinLimitEquivarianceProperties`;
- a holomorphic normalization near \(0\). For every \(C\) holomorphic at
  \(0\) that agrees near \(0\) with
  \(\bigl(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\bigr)^{-1}\) wherever every
  factor is holomorphic, and for every section \(f\), there are a
  neighbourhood \(W\) of \(0\) and a family \(H(\nu)\) such that:
  - each \(\nu \mapsto H(\nu)(g)\) is holomorphic on \(W\);
  - \(C(\nu)\,\mathrm{Eis}(\nu, f)(g) = H(\nu)(g)\) for \(\nu \in W \cap U\);
  - every \(H(\nu)\) is a smooth metaplectic form
    (`IsKPSmoothMetaplecticForm`).

## Result

`kpExceptionalResidue_of_holomorphicNormalization` concludes the two clauses
of `KPExceptionalResidueProperties` for \(\omega\):

1. there is a residue \(\theta\) (`IsKPExceptionalResidue`);
2. for every residue \(\theta\) and every section \(f\), \(\theta(f)\) is a
   smooth metaplectic form and \(\theta(R(h)f) = R(h)\,\theta(f)\) for every
   \(h\) in the cover.

## Proof

- `IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor` gives
  \(C\).
- Each \(\Lambda_{ij}\) is meromorphic on \(\mathbb C\), by the definition of
  `HeckeCharacter.IsCompletedLFunction`.
- \(U\) is dense, by the definition of `IsMeromorphicOn`.
- A function holomorphic on a neighbourhood of \(0\) in \(\mathbb C^r\) is
  analytic at \(0\)
  (`Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn`).
  Hence, for each \(f\) and \(g\), \(C \cdot \mathrm{Eis}(\cdot, f)(g)\)
  agrees on \(U\) near \(0\) with the function \(H(\cdot)(g)\), which is
  analytic at \(0\).

The three conclusions then follow:

- **Existence**: `exists_isKPExceptionalResidue_of_eventually_eq`.
- **Automorphy**: by `IsKPExceptionalResidue.eq_of_eventually_eq`,
  \(\theta(f) = H(0)\), which is a smooth metaplectic form.
- **Equivariance**:
  `IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance`. Its side
  condition, that \(R(h)f\) is again a section, is
  `rightTranslation_mem_kpEisensteinSections` (module
  `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank`).

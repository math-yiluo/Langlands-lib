# Finite-vector comparison in the canonical cuspidal space

`Langlands.Global.RestrictionSplitCentre.groupSchemeCanonicalCuspidalFiniteVectorComparison`
proves `GroupSchemeCanonicalCuspidalFiniteVectorComparisonStatement` from the module
`Langlands.Automorphic.GroupSchemeCanonicalCuspidalFiniteVectorComparisonStatement`,
with all its hypotheses on the level, the central ideal and the compact profile
kept as stated.

## From the classical image to finite vectors

Both directions start from `mem_canonicalCuspidalFormL2Image_iff_representative`
(module `Langlands.Automorphic.GroupSchemeCanonicalFullAEL2ContinuousCuspidalityProof`).
It applies to every vector of each summand and of their sum, since by
hypothesis each summand lies in `canonicalFullAEL2CuspidalSubmodule`.

A class in the classical image has a scalar automorphic representative
invariant under \(A_G\) and \(G(F)\). Descend it to the canonical quotient
and use almost-everywhere equality with the class to get a
square-integrable continuous function. Pullback to \(G(\mathbb A_F)\) is
injective on continuous functions on this quotient. It identifies the span
of the \(K_\infty\)-orbit of the descended function with the span of
the pointwise orbit of the automorphic representative. The map to \(L^2\)
intertwines right translation by `quotientContinuousL2ToLp_rightAction`.
It carries that finite-dimensional span to the orbit span of the class.
The common open finite adelic subgroup fixes the descended function by
injectivity of pullback, so it also fixes the class. These steps form the
private lemma `canonicalL2FiniteVector_of_representative` of this file.

## From finite vectors to the classical image

In the reverse direction, the canonical \(L^2\) right action is unitary
by `Langlands.Global.norm_canonicalL2RightAction`. The orthogonal projection onto each
closed invariant summand commutes with it by
`Langlands.TraceFormula.IsotypicTrace.starProjection_commute`. The orbit span
of each projected class is the linear image of the original orbit span, and
the same finite adelic subgroup fixes every projection. The theorem
`Langlands.Global.irreducibleSubrepresentationFiniteVectorAutomorphy`
(module `Langlands.Global.AdelicIrreducibleSubrepresentationFiniteVectorAutomorphyProof`)
gives an automorphic representative of each projected class. Cuspidal
membership makes `mem_canonicalCuspidalFormL2Image_iff_representative`
applicable and puts each projection in the classical image. The finite
orthogonal projection sum recovers the class by
`OrthogonalFamily.sum_projection_of_mem_iSup`, and the classical image is
closed under finite sums.

## Sources

The proof adapts the finite-sum argument in Getz–Hahn, *An Introduction
to Automorphic Representations* (2024), Theorem 9.7.3, (9.40) and
(9.42), printed pp. 265–266 (PDF pp. 277–278). It uses the
continuous, archimedean slice-wise smooth representatives with a common
finite level of Borel–Jacquet, *Automorphic Forms and Automorphic
Representations* (1979), §§4.1–4.3, printed pp. 194–195 (PDF pp. 189–190).
The algebraic tensor product in Getz–Hahn (6.1), printed p. 158
(PDF p. 172), additionally bounds the span of all archimedean slices
by a single finite-dimensional space. The criterion for continuous
cuspidality uses the mass-one proper parabolic periods.

- Getz–Hahn: literature identifier `getz-hahn-2024-automorphic-representations`,
  PDF SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
- Borel–Jacquet: literature identifier `borel-jacquet-1979-automorphic`,
  PDF SHA-256 `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.

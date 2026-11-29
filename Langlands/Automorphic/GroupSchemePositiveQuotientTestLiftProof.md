# Normalized smooth central cutoff for quotient tests

The theorem `groupSchemePositiveQuotientTestLift` proves
`GroupSchemePositiveQuotientTestLiftStatement`. Every test \(f\) on the
norm-one group that satisfies `IsPositiveQuotientTestFunction` is the
average over the intrinsic positive subgroup \(A^+\) of an ambient test
\(h\) with `IsAdelicTestFunction`. The average is taken for
`normalizedPositiveHaarMeasure`.

## A bump of mass one on the positive factor

The equivalence `positiveLogCoordinateEquiv` identifies \(A^+\) with the
real coordinate space \(I \to \mathbb R\) by logarithms. In these
coordinates the proof takes the `ContDiffBump` centred at \(0\) with inner
radius one and outer radius two. Its pullback \(b_0\) to \(A^+\) is
continuous, nonnegative and compactly supported, and it equals one at the
identity. The measure `normalizedPositiveHaarMeasure` is a Haar measure
(`normalizedPositiveHaarMeasure_isHaarMeasure`), so it is positive on
nonempty open sets and the integral \(m\) of \(b_0\) is strictly positive.
The function \(b = b_0/m\) then has integral one. Only this mass
normalization involves the measure. The comparison of the product measure
with ambient Haar measure, `measurePreserving_normOneDecomposition`, is part
of the statement's choice of measure and is not used in the proof.

## The lift

Let \(q\) be `positiveFactor` and \(p\) be `normOneProjection`. The lift is

\[
  h(g) = b(q(g))\, f(p(g)).
\]

Under the homeomorphism `normOneDecomposition`, which sends \((a, x)\) to
\(a x\), the function \(h\) becomes \((a, x) \mapsto b(a) f(x)\). Its
support lies in the product of the two compact supports, so \(h\) has
compact support.

## Smoothness on infinite slices

The private lemma `contMDiff_characterLog_slice` fixes a finite component
\(y\). It writes the logarithm of a rational character \(\chi\) at the point
with infinite component \(a\) and finite component \(y\) as the infinite
logarithm `archimedeanLogRegular` at \(a\) plus a constant. The infinite
logarithm is smooth on the manifold `smoothChartedSpace` by
`contMDiffAt_archimedeanLogRegular`, since every local value of a character
is a unit.

The private lemma `contMDiff_positiveFactor_slice` deduces that the
logarithmic coordinates of the positive factor are smooth along every
infinite slice. The inverse of character restriction on real duals is
`realCharacterDualExtend`. By it, the \(j\)-th coordinate is the logarithm
of the character `characterIndexLift` of the \(j\)-th coordinate character,
divided by the index of the image of `characterRestrict`.

The slice of \(h\) is therefore the product of the smooth bump composed
with these coordinates and the slice of the pullback of \(f\). The latter is
smooth by hypothesis. The equivalence `isPlotSmooth_iff_contMDiff` turns
both into statements about `ContMDiff` and back again.

## Finite levels

The hypothesis on \(f\) gives an open subgroup \(R\) of right invariance and
an open subgroup \(L\) of left invariance of the pullback. The proof
intersects them with the compact open subgroup
`FiniteAdelicGroupPoints.compactOpenSubgroup`. The resulting open subgroup
\(U\) is compact. Its image under `ofFinite` is a compact subgroup and lies
in the norm-one group by `compactSubgroup_le_normOneSubgroup`. Hence
translation by \(U\) fixes the positive factor (`positiveFactor_normOne`).
Since \(q\) and \(p\) are homomorphisms, \(h\) is invariant under \(U\) on
both sides.

## The averaging identity

For \(a \in A^+\) and \(x\) in the norm-one group,
`positiveFactor_mul_normOne` and `normOneProjection_positivePointMap` give
\(h(a x) = b(a) f(x)\). Integrating over \(A^+\) yields
\(\bigl(\int_{A^+} b\bigr) f(x) = f(x)\).

## Comparison with the source

The splitting \(G(\mathbb A_F) = A_G\, G(\mathbb A_F)^1\) with
\(A_G \cap G(\mathbb A_F)^1 = 1\) is Getz–Hahn (2024), §2.6,
(2.19)–(2.22) and Lemma 2.6.2, printed pp. 68–69 (PDF pp. 85–86). The
Library's `normOneDecomposition` realizes this splitting with the
intrinsic positive subgroup of the split torus \(T\) in place of
\(A_G\). The
operator \(R(f)\) of (9.2), printed p. 239 (PDF p. 251), uses tests on
\(A_G \backslash G(\mathbb A_F)\). On printed p. 240 (PDF p. 252) the
source takes these tests in the algebraic tensor product
\(C_c^\infty(A_G\backslash G(F_\infty)) \otimes C_c^\infty(G(\mathbb A_F^\infty))\),
and Theorem 9.1.2 on printed p. 241 (PDF p. 253) uses them. The Lean
proposition uses a different regularity hypothesis: smooth pullback on
infinite slices and two finite translation levels. The cited pages state
no lifting of quotient tests to ambient tests. The construction above is
the standard cutoff: multiply the pullback by a smooth function of mass
one on the central factor.

Source `getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.

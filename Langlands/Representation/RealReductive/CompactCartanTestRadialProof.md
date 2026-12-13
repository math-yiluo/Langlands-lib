# Bounded residual derivatives of compact Cartan test integrals

`Langlands.RealReductive.compactCartanTestRadial` proves `CompactCartanTestRadialStatement` for both free universes. On the regular part of the ρ-cover of an elliptic Cartan, invariant integrals of compactly supported Schwartz tests are smooth. There is a fixed finite family of residual derivative words. For every input word, its derivative of the invariant integral is the sum of those residual derivatives on invariant integrals of transformed compact tests. The transformed tests satisfy the common finite seminorm bound in the statement.

The argument uses the localization and central identity of N. R. Wallach, *Real Reductive Groups I* (1988), §§7.4.4–6, printed pp. 245–247, and the finite module argument of §7.A.4.2, printed pp. 278–280. The ρ-cover supplies the half-sum exponential locally, so the proof requires no integrality of ρ on the base Cartan.

## Localization and normalization

Connected real points give inner type. Work in the norm-one group and fix a regular point of the cover. The Cartan element lies in the maximal compact subgroup. The root condition rules out nonzero fixed vectors in the symmetric part of the norm-one Lie algebra. The compact conjugator theorem now gives, for each compact set, a compact bound on conjugators carrying nearby points into it. This is `compact_conjugators_chart`.

Apply the bound to the support of a test. Compatibility of the three measures identifies the orbital integral with the full Haar conjugation average divided by the volume of the compact Cartan subgroup. The real-root sign equals one by ellipticity. Thus `compact_integral_chart` expresses the invariant integral as that average times the Weyl denominator and the inverse volume.

## The chart identity

Choose a regular chamber element in the compact Cartan Lie algebra of the norm-one group and a sorted weight basis. Write \(L\) for `radialChartEquiv`, and \(V\) for the inverse image of the regular locus under \(y\mapsto x\widetilde{\exp}(Ly)\). This open set contains zero. Every base point in it is regular for the reductive structure of the norm-one group. The translating element fixes the compact Cartan subalgebra, which suffices even outside the identity component.

`CartanCentralAverage` and `CartanRadialSections` give a smooth section \(m_f\) on \(V\) for the chamber denominator times the full average. For a central element \(z\) with radial symbol \(r(z)\) and test action \(D(z)\), they give
\[
 r(z)\cdot m_f=m_{D(z)f}.
\]
`CartanRadialDenominator` compares the two denominators up to a constant on this chart, including the sign for a change of positive system. Together with the inverse volume this gives one scalar \(k\) independent of the test and chart variable. `CartanSectionDerivatives` gives smoothness and identifies the derivative for a real word \(w\) with
\[
 \partial_{Lw} I_f(x)=k\,(\operatorname{wordSymbol}(w)\cdot m_f)(0).
\]
Here \(I_f\) denotes the invariant integral and \(Lw\) applies \(L\) to each letter.

## Uniform order and seminorms

By `CartanResidualWords` and the Weyl-invariant symbol theorem, choose words \(u_j\) once for this basis. For every \(w\) choose central elements \(z_j\) with
\[
 \operatorname{wordSymbol}(w)=\sum_j \operatorname{wordSymbol}(u_j) r(z_j).
\]
Act on the section and evaluate at zero. The central identity replaces each \(r(z_j)\cdot m_f\) by the section of the transformed test. This proves `test_radial_at` with the same words and operators at every regular point.

Finally pull the input word back by \(L^{-1}\) and map the residual words forward by \(L\), preserving lengths. Their finite supremum bounds every residual order. `CartanCentralTestBounds` gives compact Schwartz tests representing the finitely many operators and a single bound by finitely many input seminorms for each nonnegative weight exponent. These choices precede the choice of test and depend on no evaluation point.

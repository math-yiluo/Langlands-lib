# Haar packing with a compact subgroup chart

Let \(K\) be a compact subgroup of a Hausdorff second-countable
topological group \(G\). Equip both groups with their Borel
\(\sigma\)-algebras, and let \(\nu\) on \(K\) and \(\mu\) on \(G\) be
s-finite left-invariant measures. An s-finite measure is a countable sum
of finite measures. For a compact set \(V\subset K\),
suppose \(a^{-1}V^{-1}a\subset C\). If \(D\) is compact, then
`measure_compact_mul_translate_le` bounds \(\mu(KaD)\nu(V)\) by
\(\nu(K)\mu(CD)\). The proof applies `measure_mul_mul_le` to \(aD\)
and uses left translation invariance of \(\mu\).

`CompactChartPackingStatement` expresses the packing property of the
specified measures and chart. It assumes compactness of \(K\) and a
continuous map \(\psi\colon\mathbb R^n\to K\) which is injective and has a
positive continuous chart density on an origin-centered ball. It gives
\(\varepsilon,c>0\) such that for every choice of scales \(0\le s_i\le 1\),
translation \(a\), set \(C\) and compact set \(D\), the bound
\(\mu(KaD)\operatorname{ofReal}(c\prod_i s_i)\le\nu(K)\mu(CD)\) holds
when the chart image \(V\) of the box of widths \(\varepsilon s_i\) on
either side of zero satisfies \(a^{-1}V^{-1}a\subset C\).

The theorem `compactChartPacking` proves this property with the ambient
topological group and measure hypotheses above. Its proof takes
\(\varepsilon\) to be half the chart radius and uses the positive minimum
of the density on this closed ball. The Lebesgue volume of the box is
\((2\varepsilon)^n\prod_i s_i\). The density identity gives the lower
bound on \(\nu(V)\), and `measure_compact_mul_translate_le` yields the
claimed inequality.

# Ordinary transfer factors along matching graphs

`OrdinaryWeightsStatement` derives the `GraphWeights` input to the
construction of integration charts for the Lie algebra kernel comparison
in AGIKMS, *Local Intertwining Relations and Co-tempered A-packets of
Classical Groups*, Appendix D.3.

Take an ordinary context \(C\) and data \(D\) over a nonarchimedean local
field of characteristic zero with a chosen algebraic closure. Assume
`C.CarriesRoots`, `OrdinaryGeometry C D`, compatibility of the three
kernels for a common additive character, and the pointwise ordinary kernel
comparison. Fix source and target systems of rational Cartans. For any
measure preserving linear equivalence \(e\) between a source and a target
Cartan and any open set \(U\) in the source Cartan on which \(e(v)\) is a
row and matches \(v\), the function
\[
  v\longmapsto \Delta(e(v),v)
\]
is bounded in norm on \(U\), and its extension by zero is measurable.
The measures here are the Cartan measures of the two kernels. The result
uses the pointwise comparison as an input.

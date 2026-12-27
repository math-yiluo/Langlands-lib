# Comparison of translates of a fixed product

`Coordinates.Weighted` compares the two original tests `e.f₀` and `e.g₀`.
Write \(a(x)=\prod_i a_i(x)\) for the multiplier of the local transfer
factors and \(n\) for the central isomorphism supplied by the endoscopic
measures. For every \(x\) in the positive twisted centre, admissible
triple \(U\), linked conorm \(q\) and target orbital data \(r\), it asks for

\[
 SO_r(\operatorname{shift}_{n(x)}g_0)
   = a(x) O_U(\operatorname{translate}_x f_0).
\]

`weighted_of_pieces` derives this assertion from the `OrbitalPieces`
hypothesis of [ArchCentralOrbitalPieces](ArchCentralOrbitalPieces.md).
The global hypotheses are `OrbitalAverage.Inputs`, connected reductivity,
quasi-semisimplicity at the identity, `SplitRegular`, and the test function
conditions for **these two products**. Neither a test function hypothesis
for every product nor `PureMatching` is required.

## Proof

This is an internal consequence of properness in the two orbital geometry
statements, product integration, and `Local.target_eq` from
[ArchCentralFamily](ArchCentralFamily.md).

* `good_translate` and `good_shift` use the proper endpoint maps on the
  special and homogeneous spaces. Composing with left translation preserves
  properness. The inverse image of the compact support of the given test
  controls the support of the weighted pullback. The continuous weight
  includes the full character pairing and sign. Finiteness of the measure
  on compact sets gives integrability. For the target, `chart_mul` identifies
  the shifted test in the chart at the diagonal conorm.
* `source_pull` and `target_shift` identify the two translated global products
  with products of the translated local tests. The target is used without
  rescaling. For every local regular row, its target value is the source
  value multiplied by \(a_i(x)\). By `Interpolates.scale_eq`, taking one
  coefficient vector on the two translated samples preserves this equation
  for the local integrals of each piece.
* `special_expansion` and `stable_expansion` apply to these translates by
  the first step. Multiplying over the places and summing over the pieces,
  with their common integrated tail weights, gives the displayed equation.

`Weighted.at_one` gives matching at all linked conorms before translation.
When the multiplier is trivial, `Weighted.matchesTranslates` gives matching
at every translate and `averaged_of_pieces` applies `OrbitalAverage.averaged`
with the specified elliptic measures. The proof supplies neither the
product decompositions nor cancellation of the multiplier.

# Class coverage in a chamber

The [incidence criterion](LocalPrincipalIncidence.md) puts translated
Levi cosets inside a common chamber. This module proves two criteria for
`Descent.ClassCover` on such a coset and constructs the row used in the
second criterion.
The assertions about chambers, central families and bifactor descent enter
as explicit hypotheses.

For a central shift \(z\), `Descent.InChamber` relates an ambient orbit \(x\)
to a Levi orbit \(y\). It requires a measured change of representative of
\(x\) and a shift of \(y\) by \(z\). The resulting orbits must form an
extension pair with the Levi point in the chamber.

* `Descent.OnRay.cover_empty` handles an empty family of Levi indices.
  Strictness holds on the ray. Any ambient hit on the translated coset would
  give a hit in the chamber, contradicting avoidance. The other requirements
  follow from separation of ambient representatives and emptiness.
* `Descent.OnRay.cover` starts with a bijection from Levi to ambient indices
  respecting the prescribed relation and `InChamber`. For each matched pair,
  `ChamberStatement` gives the equivalence of conjugacy to a point of the
  coset and conjugacy to its translated image. It also supplies the measured
  class correspondence when the Levi orbit meets the coset. For uniqueness
  on the Levi side, two conjugate orbits meeting the coset share a conjugate
  point there. Their ambient mates are conjugate to its image, hence equal
  as indices by separation. Injectivity gives equal Levi indices. Surjectivity
  and the conjugacy equivalence give reverse coverage.

`Deforms.row` assumes that every source and target orbit in an ambient row
\(R\) hits the respective chamber image. Repleteness gives a row \(S\) with
the representatives moved to these images. The deformation hypothesis for
\(S\) and `CentralFamilyStatement` give a restriction \(U\) and a row \(V\)
of the enlarged family. Composing the bijections
\(V \to U \to S \to R\) on each side yields the required index maps.
The change of representatives preserves factors, the restriction factors
agree by `Row.Factors.eq` under `LeviBifactorStatement`, and translation
contributes the given central scalar. On each side, `Descent.inclusion`
identifies the image of the shifted Levi point with the new ambient point.
Injectivity of the chart embedding recovers membership in the chamber.

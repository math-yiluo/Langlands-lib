# Common matching rows in the auxiliary Levi

`commonDensity` proves [CommonDensityStatement](RegularDetection.md) over
nonarchimedean local fields of characteristic zero. The ambient and Levi
sources are connected reductive and both twists have finite geometric
outer order. For the given auxiliary Levi coordinates `W` and norm data
`N` and `n`, work in the space `Regular ψ` of strongly regular rational
points of the auxiliary Levi.

The proof applies [`NormDensityStatement.common`](NormDensity.md) to
[`normDensity`](NormDensityProof.md). This gives two uses of density
of the interior of the strong norm locus, one for each endoscopic space.
The auxiliary extensions supply quasi-split targets and geometrically
inner twists for both applications.

* On the Levi, `NormData.rows_dense` gives a dense open subset of the
  matching rows `n.rows B`, namely their interior relative to `Regular ψ`.
* For the ambient space, `NormData.ambient_dense` gives density of
  `W.ambientRows N` in that same space. It uses the conjugation-invariant
  norm locus downstairs, its dense pullback along the Levi chart and
  openness of auxiliary projection. It also imposes strong regularity of
  the image in the ambient auxiliary space.

Every nonempty open subset of `Regular ψ` meets the interior of `n.rows B`
in a nonempty open set, which therefore meets `W.ambientRows N`. A point
in this intersection belongs to `W.commonRows N n` by definition, proving
the required density. Both matching conditions concern
[geometric source classes](GeometricNorm.md), so neither requires a rational
source representative.

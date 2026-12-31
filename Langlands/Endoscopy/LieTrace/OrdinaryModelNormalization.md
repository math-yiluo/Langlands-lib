# Normalizing the family bases from one regular parameter

Fix an ordinary context for a group $G$ with the same ambient group on
both sides of the twist, a pointed datum realizing its endoscopy and
`RowModels` $R$ over a nonarchimedean local field of characteristic zero.
Use an algebraic closure for the ordinary data. Write $x_c$ for the
ambient family base at the image of a common regular parameter $c$.

`R.RegularBase` asks for one such $c$ with discriminant factor one at
$x_c$ and a rational translate of $x_c$ in the hyperspecial Lie lattice
of the specified ambient model. This condition concerns a rational
orbit inside the full stable fibre.

`R.normalized` assumes ordinary geometry, the identity twist with trivial
cochain, and the normalization of the transfer factor at every matching
pair whose ambient point lies in that lattice and has discriminant factor
one. It also assumes `R.RegularBase` and a cover alignment of the ambient
family preserving all root and coroot pairings. It gives `R.Normalized D`,
meaning the factor is one at each row and its corresponding ambient family
base. It leaves the two existence hypotheses separate.

The proof is a deduction from variation and the common splitting projection.

* A representative of any common parameter gives endoscopic toral
  coordinates by reversing the field transport and the transpose of the
  cocharacter identification. The endoscopic family supplies a rational
  point $y$ with those coordinates.
* `variation_base` compares the factor at $x_c$ with its value at a
  rational translate. Both variation formulas use the very same rational
  class index, so the values agree. At the parameter in `RegularBase`,
  the integral translate is a matching point and still has discriminant
  factor one. Hence the prescribed normalization gives $\Delta(y,x_c)=1$.
* `image_splitsOver` uses the ambient chart provided by `exists_splitsOver`
  and descends the identification with an endoscopic chart to an admissible
  rational image. The projected splitting function is `L.error` for the
  same alignment $L$ at every base. `OrdinaryGeometry.one_of_splitsOver`
  compares each row with the normalized pair.

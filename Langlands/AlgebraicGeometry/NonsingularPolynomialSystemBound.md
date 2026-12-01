# A uniform bound for nonsingular solutions of square polynomial systems

Let `R` be a commutative ring and let `q` be a fixed family of polynomials
with coefficients in `R`, indexed by the same finite type as the variables.
For a field `K` with an `R`-algebra structure, a nonsingular solution is a
tuple in `K` where the polynomials vanish and the determinant of their
formal partial derivatives is nonzero. The theorem
`nonsingularPolynomialSystemBound` gives a natural number that bounds the
number of such solutions for every field `K` and every coefficient map.

The proof takes the quotient of the polynomial ring by the relations `q`
and localizes at the image of their Jacobian determinant. The square
presentation and the localization presentation have the same number
of variables and relations. Their composition has invertible Jacobian
and relative dimension zero, so the resulting algebra is étale. A
nonsingular solution gives an evaluation map on the quotient and then on
the localization. The images of the variables recover the solution, so
this assignment is injective. The uniform bound for points of an étale
algebra, `EtaleAlgebraPointBound.hom_finite_card_le`, supplies the
cardinality bound independently of the field and the coefficient map.

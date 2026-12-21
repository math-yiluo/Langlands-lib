# Determinant of the radical on a rational chart

The local height family in Halleck-Dubé §16.1 motivates the following
auxiliary construction. For a rational parabolic chart with common Levi
$M$, `LocalLevi.RadicalModel` gives an affine finite type representative
of the dynamic unipotent subgroup. Dynamic representability supplies one
for each chart. The centralizer of the presenting cocharacter is $M$,
so its action by conjugation on the radical defines a rational character
`det` of $M$ by taking the determinant on the Lie algebra.

`height_nonpos` evaluates the chart height at this character on any
other chart's radical. Write the input as $m u k$ in the first chart.
The element $m u m^{-1}$ belongs to the first radical by normality, and
the second chart's cocharacter factors through the common torus and
hence through the first parabolic. The integral position supplied by
the integral model allows `Dynamic.iwasawaDeterminantSign` to give
$|\det(m)|\leq 1$. The height on the input equals the valuation height
of $m$. Multiplication by the positive number $\log q$ gives the
logarithm of this absolute value and proves the stated sign.

`restrict_det` computes the same character over the separable closure
in the torus of the Levi pinning. Conjugation on the radical commutes
with base change by its characterization after inclusion, checked on
test schemes. The base change identity for the restricted determinant
and `Dynamic.centralizerDeterminantCharacter_restrict` then give the
sum of all characters positive on the chart cocharacter, weighted by
the dimensions of their weight spaces in the ambient Lie algebra.

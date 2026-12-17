# Root congruences on the cameral cover

`Cameral.Wall.dvd` strengthens the geometric root condition in
`CameralRootCondition` to a congruence over any commutative test ring.
This is the algebraic step needed to apply the root conjugation formulas
in the reverse inclusion of Ngô, Proposition 2.4.7.

Let \(y\) be a ring map from the coordinate ring of the cameral cover of a
test to a ring \(B\). Write \(d\) for the image of the root linear form and
\(t\) for the image of the value of the corresponding character on an
equivariant point satisfying the root conditions. Then \(d\mid t-1\).

Indeed, first suppose \(d=0\). The reflection acts trivially after applying
\(y\), by the reflection formula on the linear generators and tensor
induction as in `Cameral.reflectionFixed_of_vanish`. Thus equivariance and
the change of sign of the root give \(t^2=1\). The geometric condition in
`Cameral.mem_rootPoints_iff` excludes the value \(-1\) after every map
from \(B\) to an algebraically closed field. Hence \(t+1\) is a unit,
since otherwise a maximal ideal and an algebraic closure of its residue
field would contradict that condition. Cancelling \(t+1\) yields \(t=1\)
in \(B\) itself. Apply this result to \(B/(d)\) to obtain the divisibility.

`exists_torus` evaluates the equivariant point at a lift to the toral
cover, using the monomial description of `SplitCharacterPoint.universalPoint`
to realize the character values by a torus point \(s\). `exists_parameter`
provides \(q\) with \(\alpha(s)-1=dq\). For any change of coefficients
where \(dc=-1\), `extend_conj` rewrites \(u(c)s u(c)^{-1}\) as the image
of \(u(q)s\) by `Cameral.Wall.conj_torus`. This last expression is defined
over the original ring.

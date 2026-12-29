# A frame over the function field and its open representatives

Let \(X\) be a smooth integral curve over a field, and evaluate the
curve family over the ground field itself. The projection of this
family \(Y\) onto \(X\) is an isomorphism. Let \(s\) be a finite
set of closed points of \(X\), with complement \(U_s\) in the family.
Write \(\eta=\operatorname{Spec} k(Y)\) for `genericTest`.

`genericAway` factors \(\eta\to Y\) through \(U_s\). If the generic
point projected to a closed mark, every point of \(X\) would equal
that mark by specialization and surjectivity. This contradicts the
dimension of the curve. The required factorization then comes from
the map to the open from the spectrum of the generic stalk.

For \(Z\) separated over \(Y\), `genericAway_ext` says that two
sections of \(Z\) on \(U_s\) agreeing on \(\eta\) coincide. Indeed,
the map from the generic stalk is dominant, so its factor through
the open immersion is dominant as well. The open is reduced, and
the separatedness criterion for equality of maps applies.

If \(X\) has Noetherian underlying space and \(Z\to Y\) is locally
of finite type, `exists_spreadAway` realizes each prescribed point
of \(Z(\eta)\) by a section on \(U_t\) for some finite enlargement
\(t\supseteq s\) by closed points. `spreadFrame` extends this point
on a dense open. `exists_marks_inside` places \(U_t\) inside that
open, and `spreadAt_generic` recovers the original point.

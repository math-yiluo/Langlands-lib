# Extension along the central factor and constant terms

`CoverAlmostLaws` expresses the second constant-term identity in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.2, p. 347,
\[
 \iota_{M,M^\star}(\varphi_{M^\star})
       =(\iota_{G,G^\star}\varphi)_{M,\omega}.
\]
Here \(\varphi\) is compact and supported in \(V^\star\). Its
extension by the rule \(f(zq(x))=\varphi(x)\) of III.3.1, p. 344,
is almost compact and zero off \(V\). The same rule extends the star
constant term to \(g\) on \(M(F)\).

`AlmostConstant` specifies a class by its compact height components.
For a Levi height \(h\), take the ambient component at its image under
the affine height projection, take the normalized compact constant
term, then retain only the Levi component at \(h\). The theorem says
the class of \(g\) is the unique class with these components and
identifies its orbital values at all common regular points. It asserts
existence on the image of the covering extension.

The statement assumes the compatible Levi charts, support conditions
and descent laws of `CoverConstantLaws`, regular passage on both groups
and a finite Levi transversal. The star constant term has trivial
character. The downstairs constant term uses \(\omega\) and the
positive square root of the modulus, with Iwasawa measures from the
source Levi. The regular orbital formulas use the matched quotient
measures of III.3.1(ii), pp. 344–345. No extra scalar occurs in
extension along the central factor.

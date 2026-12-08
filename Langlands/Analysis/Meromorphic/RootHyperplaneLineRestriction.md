# Meromorphic restriction to a line transverse to the root hyperplanes

`regularizedLineRestriction f D v` evaluates `regularization f D`
at \(zv\). The set \(D\) is the domain on which the clearing data
represent the given function \(f\).

`meromorphic_regularizedLineRestriction` assumes that \(D\) is dense in
\(\mathbb C^n\), that \(f\) has root-hyperplane pole data there for forms
\(\ell_\beta\) indexed by \(R\), and that \(\ell_\beta(v)\ne0\) for
every \(\beta\in R\). It proves that the restriction is meromorphic
in the one-variable sense `Meromorphic`.

At each \(z_0v\), the pole data give an open neighborhood, a
holomorphic numerator \(H\), and the clearing product \(q\) of root
forms centered at \(z_0v\), with its prescribed power. On the line
each root factor becomes \((z-z_0)\ell_\beta(v)\). Hence the
denominator is nonzero for \(z\ne z_0\). The regularization formula
identifies the restriction with \(H(zv)/q(zv)\) in a punctured
neighborhood of \(z_0\). This is a quotient of holomorphic germs.

`exists_meromorphic_smul_line_of_hasRootHyperplanePoles` uses the
same argument for a complex parameter space given in linear
coordinates. It gives a meromorphic function on \(\mathbb C\)
agreeing with \(f(zv)\) at each \(z\) for which \(zv\in D\).
In a finite basis the pole data pull back along the coordinate
equivalence. The regularization agrees with \(f\) on the original
domain, which yields the equality on the line.

The proof specializes the clearing data and regularization from
`RootHyperplaneRestriction` to a complex line. The one-variable
conclusion uses Mathlib's stability of `MeromorphicAt` under
quotients and equality on a punctured neighborhood.

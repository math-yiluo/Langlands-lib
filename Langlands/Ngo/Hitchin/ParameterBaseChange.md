# The generically regular locus after a change of ground scheme

The opening of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§6.1, p. 104, uses pointed spaces with varying marks to describe an
open on the original generically regular base. `ParameterBaseChangeStatement`
isolates the comparison needed when the marks are taken after extending
the ground field. It applies over schemes.

Let \(X_0\to B_0\) be smooth, let \(B\to B_0\) be arbitrary and let
\(X\to B\) be the smooth pullback, with map \(q:X\to X_0\).
Take a parameter \(a_0:A_0\times_{B_0}X_0\to C_0\) over \(X_0\) and
a \(B_0\)-map \(f:A\to A_0\) from a \(B\)-scheme. `changedParameter`
restricts \(a_0\) along \(f\) and uses `changeParameter` to form a
section over the changed curve, with coefficients \(C=C_0\times_{X_0}X\).
`changedFamilyMap` identifies the changed family with the family for
\(A\) viewed over \(B_0\), then maps it to the original family by \(f\).

`ComparesParameters` asserts that the square of families over \(f\) is
cartesian and the parameters commute with the given coefficient map.
The statement asserts this for the maps above and \(C\to C_0\). For
any open in \(C_0\) and its inverse image in \(C\), the generically
regular locus in \(A\) equals the inverse image of that in \(A_0\).
Here generic regularity means that the family fibre meets the chosen
open under the parameter. There is a unique induced map of the two
open subschemes forming a pullback square. When \(A\) itself is the
base change of \(A_0\) and \(B\to B_0\) is integral and surjective,
the induced map is integral and surjective as well.

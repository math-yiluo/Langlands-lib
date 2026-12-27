# Factorization by joint restriction of orbital measures

The normalization by a measure ratio in J. Arthur, *A stable trace
formula I. General expansions*, §1, (1.4), and the product of tests
in §2, pp. 30–32, motivate this sufficient measure condition for the
regular tensor calculation. It applies in particular to the unbounded
added classes appearing in a regular stable sum.

Write \(W=S\setminus V\). `originalImage` takes the ordinary
centralizer quotient measure, pushes it to the height group by
conjugation, and includes the result in the disjoint union of
components at \(V\). This measure is s-finite. The centralizer
quotient is a continuous image of a sigma-compact space and its
regular measure is finite on compact sets. `jointImage` instead starts
at \(S\) and retains both restrictions, including the component labels.

`splitPoints` is the homeomorphism between the unrestricted component
and its two factors. It makes the joint map on the height subgroup
a closed embedding, using closedness of the height subgroup and of
the inclusions into the two disjoint unions. The conjugacy measure
statement supplies measurable embeddings of the quotient orbits.
Consequently `integral_original` and `integral_joint` change variables
by measurable embeddings. The original test is extended by zero off
its height domain, as in the defining tensor law. The formulas here
use the Bochner integral with its usual total definition.
`value_tensor_of_prod` applies the product integral formula to the
separated factors when the joint image equals the product of the
original image with an s-finite added measure.

`RegularFibreMeasures` requires, for a fixed regular stable class and
added factor, one such added measure and a nonzero relative ratio
\(r\). On each original orbital index in the fibre it requires
representing quotient measures with that product identity and with
orbital ratios \(a\) at \(S\) and \(ar\) at \(V\). Both ratios include
convergence on their test spaces. The individual \(a\) can vary.
`factor` cancels \(a\), giving the common scalar
\(r\int g\,d\nu\) for the added test \(g\).

`regularProductsOfMeasures` uses this calculation on unbounded fibres
and the geometric coverage from `UnramifiedRegularProducts`. It
assumes the local height comparison maps, the conjugacy measure
statement and the stated product normalizations. It does not establish
that arbitrary choices of orbital measures have these normalizations.

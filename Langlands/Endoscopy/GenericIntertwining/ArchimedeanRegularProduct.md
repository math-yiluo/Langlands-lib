# Products of scaled Weyl families and their smooth values

The meromorphic identity and the identification of a smooth value use
different inputs. A normalizing scalar can have a zero at a pole of the
integral. The product of their arbitrarily assigned point values need
not give the limiting operator. The following arguments derive rules for
independently extended families from `ArchimedeanReindex`, the finite
expansions of `ArchimedeanPicture` and the smooth topology of
`ArchimedeanFlatTopology`.

## Comparing families

`MeromorphicFamily.Agrees` compares compact-finite tests on the intersection
of two regular domains. Transitivity requires an argument because the
intermediate domain may exclude a point in the other two. The proof uses
the scalar identity theorem with the intermediate domain as the nonempty
open set of comparison. `Product.joinFamily_congr` uses preservation of
compact-finite vectors by the first factor to compare the second on its
actual inputs.

For a meromorphic scalar \(c\), `A.scale` takes the pointwise multiple
with regular domain restricted to the intersection. Suppose the direct
family agrees with the product, and three other meromorphic families agree
with multiples of the first, second and direct families by \(c,d,e\).
If on some nonempty open set
\[
  e(\nu)=c(\nu)d(a_{\rm par}\nu),
\]
then `Product.agrees_scaled_join` proves the product for the three new
families. On the common regular part this follows from `Product.join_smul`.
The identity theorem, transitivity and compatibility with composition
remove the auxiliary domain restrictions. This is a rule for applying a
scalar comparison supplied separately.

## Specializing the product

`A.RegularAt ν` is a sufficient limit condition for specialization. It
requires continuity of the assigned operator between the smooth induction
spaces and continuity of each scalar test at \(\nu\) within `A.regular`.
It makes no claim of holomorphic extension to a neighborhood. Inside
`A.regular` the scalar condition follows from holomorphy.

`Agrees.specialize` takes both limits within the common domain. Its
density makes this a nontrivial filter. Continuous Hilbert functionals
separate the two limits, so the operators agree on compact-finite vectors.
Density in the smooth topology and continuity of the embeddings give
equality on all smooth sections for unitary inducing data.

`Product.continuous_align` proves continuity of the zero-Levi correction
by evaluating on the compact group and applying the closed graph criterion
for smooth induction. `Product.regularAt_joinFamily` composes the smooth
maps and pulls the second limit back by the continuous parameter
equivalence. The finite expansion for `Product.join_limit` handles the
varying intermediate vector using admissibility. Finally
`Product.specialize_join` gives the corrected product on all smooth
sections at the assigned parameter, even if it lies outside the original
three regular domains. Establishing these limit hypotheses for individual
normalized operators is a separate analytic question.

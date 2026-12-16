# Translation of the joint transfer along a lifted split centre

For an ordinary function $a$ of the tuple of infinite matrices, `splitTranslate a t` multiplies all its arguments on the left by the respective components of the scalar section of determinant norm $t$. Let $z$ be a continuous homomorphism from the positive reals into the pure archimedean cover, projecting to this section at each infinite place. For a family of matching operators satisfying `MatchesSplitScalar`, `jointTransfer_splitTranslate` proves
$$
 (T a)(z(t^n)g)=T(\operatorname{splitTranslate}(a,t))(g).
$$
No product decomposition or regularity of $a$ is needed.

For fixed $g$ the archimedean weight at $z(t)g$ is a product of local weights, as seen by lifting each element through `kpArchAssembly`. The possible local values belong to finite sets by `MatchesSplitScalar`. There are finitely many infinite places, so the product also takes only finitely many values. It is continuous on the positive reals by `continuous_kpArchTensor` and hence constant by connectedness. The formula follows from the matrix substitution law at each place.

`exists_signedTransferData_splitScalar` chooses a family satisfying both scalar matching and `MatchesSplitScalar`. At each place use the triangular matching with dilation and convert its dilation property to completion coordinates. At the distinguished place use the triangular matching in the specified model so its lifts are available for the triangular integrals.

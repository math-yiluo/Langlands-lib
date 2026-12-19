# Inversion products from tests at adjacent exchanges

For the reduction of AGIKMS §§2.1–2.3, `BlockModels.TestProduct` records a
nonempty length-additive factorization of a GL block permutation. Its data
refer to the operator, inducing representation, and two Whittaker
functionals of a `Lift.Segment`. The coefficient table $C$ uses the labels
of the incoming blocks. For a segment $X$, `Lift.Segment.Coefficient` at $c$
means
$$
   c\,\Lambda_{\rm out}(J_X f)=\Lambda_{\rm in}(f)\qquad\text{for every }f.
$$

## Adjacent exchanges

A leaf exchanges positions $i,j$ with $i+1=j$. It requires a `Lift.TestStep`
for the specified GL quotient measure and scalar $C(i,j)$. This condition
provides a common larger Levi and two refinements, a representative in a
compact subgroup of the larger Levi, and the ambient and inner Weyl integral
formulas with the transported measure. It includes the closed Levi and
compact subgroup exhaustion hypotheses for induction of the operator.

For the Whittaker comparison it requires an open quotient chart with locally
compact domain, dimension one on the source, and the two `IsTestJacquet`
formulas on the same outer cell. Each formula can come from its own
continuation in `TestJacquet`. The only coefficient calculation required
on the inner operator is the equation at one section with nonzero inner
source value. `Lift.TestStep.coefficient` applies `coefficient_of_test` to
prove the full equation at this leaf.

## Multiplication

For $w=\tau\sigma$ of additive inversion count, the rightmost factor acts
first. The split provides two actual operators with a common intermediate
functional. The second target is the pullback of the final functional under
the change of representatives. The first table is $C$ and the second is
$C\circ (\sigma^{-1}\times\sigma^{-1})$ on the permuted shape. The full
operator must satisfy the smooth Weyl integral formula as well. Internal
nodes require no Jacquet test on a larger cell.

`TestProduct.coefficient` proves the equation at
$\prod_{(i,j)\in\operatorname{Inv}(w)} C(i,j)$. At each split `weyl_comp`
identifies the represented operator with the aligned composite by the
measured product chart. `LiftProduct.Split.coefficient` composes the two
equations by substitution. Length additivity decomposes the inversion set
as the disjoint union for the first factor and the relabelled second factor,
so the product of their coefficients is exactly the asserted product.
The theorem is conditional on the displayed integral and test data. It
does not construct these data for every inducing representation.

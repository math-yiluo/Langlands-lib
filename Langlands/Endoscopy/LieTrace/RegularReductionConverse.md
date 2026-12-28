# Toral reduction of an element of unit discriminant

This is an intermediate converse to the implication in
[RegularReduction](RegularReduction.md). For a reductive integral model
over the integers of a nonarchimedean local field, let \(x\) be integral
and regular on the generic fibre. If `lieDiscriminantFactor F x = 1`,
then `toralReduction_of_discriminantFactor` shows that the reduction
\(y\) belongs to the Lie algebra of a maximal torus \(T\) of the special
fibre and that
\[
\operatorname{Lie} Z_G(y)=\operatorname{im}(\operatorname{Lie} T\to\operatorname{Lie} G),
\]
where \(G\) denotes the special fibre. This pair of properties is
`ToralWithMinimalKernel`. It makes no assertion about other components
of the centralizer and needs no lower bound on the residue characteristic.

The argument for `toralWithMinimalKernel_of_discriminant` adapts the
Jordan decomposition argument of
[`RegularGeneric.exists_maximalTorus_of_coeff_ne_zero`](../LieKernel/RegularGeneric.md)
to a perfect field. Instead of producing a regular slice in each maximal
torus it assumes that the dimension of the kernel of \(A=\operatorname{ad} y\)
is at most the dimension of each maximal torus. Choose a maximal torus
containing the semisimple component of \(y\) in its Lie algebra. Its Lie
image lies in the Lie centralizer of that component and hence in the
generalized zero eigenspace of \(A\). By
[`lieDiscriminant_eq_signed_coeff`](../Weighted/LieUnitDiscriminant.md),
nonvanishing of the discriminant gives a nonzero characteristic coefficient
at the dimension of the kernel. Thus the trailing degree, which equals
the dimension of the generalized zero eigenspace, is at most the dimension
of the kernel. This proves equality with the torus Lie image. In particular
\(y\) itself lies in that image since \([y,y]=0\). Commutativity of the
torus then gives the reverse inclusion into the kernel.

For the application to an integral model, the residue field is finite and
therefore perfect. The
[discriminant criterion](../Weighted/HyperspecialCentralizer.md) gives
nonvanishing on the special fibre and equality of kernel dimensions.
The generic centralizer is a maximal torus, so the
[comparison across fibres](../../GroupScheme/IntegralModel/MaximalTorusDimension.md)
gives the required dimension bound with equality.

# Tensoring coefficient maps for relative cohomology

For the group and Lie algebra actions defining relative cohomology,
`tensorRightCoefficientIntertwiners` sends a coefficient intertwiner \(f\)
to \(f\otimes 1\). It is linear in \(f\). On pure tensors the group action is
the product of the two actions, and the Lie algebra action is the sum of
its actions on the separate factors. These formulas reduce commutation
on the tensor products to commutation on the original coefficients.

If \(g f=1\), `tensorRightCoefficientIntertwiners_retraction` proves
\((g\otimes 1)(f\otimes 1)=1\) by evaluation on pure tensors. This lets a
splitting of archimedean modules induce a splitting on relative cohomology
after tensoring with the coefficient representation. The action of an
algebra on the left tensor factor is the usual `TensorProduct.leftModule`
action. `tensorRight_lsmul_mem_coefficientIntertwiners` shows that if the
algebra acts by coefficient intertwiners on that factor, then it acts by
coefficient intertwiners on the tensor product as well.

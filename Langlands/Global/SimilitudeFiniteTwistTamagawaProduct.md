# The common finite trace product scale for Hermitian twists

The local masses `FiniteTwistTraceCylinders.localKernelOrderMass` and
`twistLocalKernelOrderMass` measure the compact open kernel levels in the
completed order by the special unitary trace Haar measures. The exceptional
set of a pair of finite twist trace cylinders can be chosen to contain
every place where these masses differ.

Suppose the product of the original masses over the complement of the
exceptional set converges to \(M>0\). When the local masses agree there,
the twisted product has the same limit. For each group separately,
`HasProd.mul_compl` combines this limit with the product of its exceptional
order masses. The latter is the base mass in the definition of its finite
reference Haar measure. Thus `isTamagawaFiniteProduct_smul_kernelHaar`
shows that scaling each reference Haar measure by \(M\) gives the finite
trace product with factors and residue one in
`KottwitzGlobal.IsTamagawaFiniteProduct`.

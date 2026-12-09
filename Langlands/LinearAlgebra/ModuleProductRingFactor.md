# Extension of scalars to a factor of a product ring

Let \(A=\prod_i R_i\) be a product of commutative rings and let \(M_i\)
be an \(R_i\)-module. Equip \(\prod_i M_i\) with the componentwise
\(A\)-action. For the evaluation homomorphism \(A\to R_j\), the isomorphism
`extendScalarsProductModuleIso` identifies
\(R_j\otimes_A\prod_i M_i\) with \(M_j\). Its forward map takes
\(1\otimes x\) to \(x_j\).

Evaluation on the module product is linear over \(A\) after restriction of
scalars. Its adjoint under extension and restriction of scalars supplies the
forward map. The inverse sends \(y\in M_j\) to the tensor of \(1\) with the
vector supported at \(j\) with entry \(y\). Tensor balancing moves the ring
element supported at \(j\) from the module vector to the first factor, where
it acts by evaluation. This proves linearity of the inverse and proves the
composite identity on tensors \(1\otimes x\), which generate the extended
module over \(R_j\). The other composite is evaluation of the supported vector.

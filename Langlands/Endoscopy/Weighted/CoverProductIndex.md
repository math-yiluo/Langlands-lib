# Integral index of the product isogeny

The passage through the connected centre and the simply connected cover
in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146, motivates the following integral count. It isolates a finite
factor in the comparison of hyperspecial and stabilizer measures.

For a homomorphism \(f:Z\times H\to G\) and subgroups \(W,J\) of the
factors, `integralKernel` is \(\ker(f)\cap(W\times J)\).
Suppose that all three groups have smooth reductions over a ring
complete for the reduction ideal, the integral subgroups are \(W,J,K\),
and \(f(W\times J)\subseteq K\). Assume the product has the étale fibers
of `EtaleProductFibers`, the target residue group is finite, and its
order is the product of the two source residue orders. Then
`EtaleProductFibers.integral_index` proves
\[
  [K:f(W\times J)] = \#\operatorname{integralKernel}(f,W,J) \ne 0 .
\]

Indeed the first congruence subgroups have indices given by the residue
orders, by surjectivity of reduction. The product of the two first
congruence subgroups therefore has the same finite index as the target
first congruence subgroup, and maps bijectively to it. The general lemma
`image_index_of_equal_indices` factors this common index twice. On the
source, `projected_index_factor` gives the kernel order times the index
between the two images, since the smaller subgroup meets the kernel
trivially. On the target, multiplicativity gives the same image factor
times the desired index. Finiteness permits cancellation. No normality of
the product image or surjectivity on integral points is needed.

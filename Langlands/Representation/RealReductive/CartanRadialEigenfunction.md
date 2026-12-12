# Finite exponential expansion for invariant radial equations

`IsCartanDirectionalAction` describes an operator module evaluated as functions
on a real normed vector space. On the specified open set the evaluated functions
are differentiable, and evaluating the action of a directional symbol agrees
with taking the corresponding directional derivative.

`exists_eq_const_mul_exp_of_fderiv_eq_mul` solves the simultaneous first-order
system with a continuous real-linear complex weight \(\omega\). The derivative
of \(e^{-\omega(x)}f(x)\) vanishes by the product rule. This function is constant
on the open preconnected set, so \(f(x)=c e^{\omega(x)}\) there.

`exists_sum_exp_of_invariant_radial_eigen` assumes an invariant eigenvector and
that the orbit characters on the directional symbols give pairwise distinct
weights. A direction outside the finitely many kernels of pairwise weight
differences separates the orbit characters. The joint eigenspace decomposition
from `CartanInvariantEigenvectors` then writes the vector as a sum of joint
eigenvectors. Each evaluated summand satisfies the first-order system at its
weight, which gives the finite exponential expansion.

This is the existence step in the passage from invariant constant-coefficient
equations to orbit exponentials in Harish-Chandra, *Discrete Series for
Semisimple Lie Groups I*, §12, Lemma 24, p. 269. The operator action and
identification of the weights are hypotheses of the formulation here.

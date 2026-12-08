# Smooth vectors of the compact Banach complex standard module

The equivalence `smoothEquiv` identifies the smooth complex principal series with
the smooth vectors of its compact sup-norm realization. Both orbit smoothness
and Lie differentiation are taken over \(\mathbb R\).

For a standard function \(f\), its orbit in continuous unitary profiles is
given by \((g,k)\mapsto f(kg)\). This function is smooth jointly on invertible
matrices in both arguments. The compact-parameter smoothness theorem passes
to the space of continuous profiles, and the closed-submodule theorem gives
smoothness in the Banach carrier. Evaluation at each \(k\) commutes with the
Banach Lie derivative by the chain rule, yielding the scalar right derivative
of \(f\).

Conversely, evaluate the orbit of a smooth Banach vector at the unitary
identity to obtain a smooth function. This function agrees with the Gram
extension of the profile. For each fixed group argument, evaluation of the
extension varies continuously with the profile. Its inducing covariance
therefore extends from the dense image of the original standard module.
Restriction to the unitary group recovers the input profile.

The argument applies the compact realization at the start of §8 (PDF p. 34)
of Bernstein–Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*
([arXiv:0812.1684v3](https://arxiv.org/abs/0812.1684v3)), using the joint
continuity and restriction identities of `ComplexStandardCompactBanachAction`.

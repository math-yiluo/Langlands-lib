# Determining a paired extension from tests on one component

`Langlands.Endoscopy.Tempered.SupportedPowersStatement` gives two sufficient criteria for the comparison in [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.2, pp. 181–182. They are derived from the extension and trace conventions of §§1.7 and 1.10, pp. 24 and 29–30, and the product test argument of Lemma 6.3.1, pp. 106–107. The extra bound, equality of powers and square identity below are alternative hypotheses introduced here. Their validity in particular applications requires separate justification.

Write $Q$ for the reference packet, $c_j$ for the full class of occurrence $j$, $\chi_j$ for its pairing and $d$ for the index of the identity component. Assume $s_\psi=0$. In the even orthogonal case `ReferenceComponents` supplies test splitting and a determinant action on $Q$. No action on the family being compared is assumed.

`SupportedPowers.TraceAt` means that for every test $h$ supported as prescribed by $s$,

$$
 d^{-1}\sum_j \chi_j(s_\psi) z(c_j)\Theta_{c_j}(h)=D_Q(s,h),
$$

where $D_Q$ is the reference packet distribution. For the full even orthogonal group require in addition either $|z(c)|\leq 1$ for all $c$ or the analogous identity at $0$ with weights $z(c)^2$. The first conclusion is $z(c_k)=\chi_k(s)$ whenever all occurrences of $c_k$ have the same value at $s$. Multiplicities are retained.

The second conclusion concerns two extensions $E_c,F_c$ of each admissible irreducible $\pi_c$ on a common inducing group, for the same automorphism. For a fixed Haar measure, `SupportedPowers.Test` at $(s,n)$ supplies tests $f(h)$ and a common $b\ne 0$. For all allowed $h$ it requires

$$
 \operatorname{tr}(\pi_c(f(h))F_c^n)=b\Theta_c(h),\qquad
 d^{-1}\sum_j \chi_j(s_\psi)\operatorname{tr}(\pi_{c_j}(f(h))E_{c_j}^n)=b D_Q(s,h).
$$

Assume this at $(s,1)$. For the full even orthogonal case also assume either that for each class some positive powers $E_c^{n_c}$ and $F_c^{n_c}$ agree, or that `Test` holds at $(0,2)$, possibly with a different test family and factor. Then $E_{c_k}=\chi_k(s) F_{c_k}$ as linear maps on each class with common sign at $s$. This imposes no order on the normalizer representative.

The reason for the extra hypothesis is that component tests see an average of two scalars related by the determinant twist. A bound by one forces both entries of an average of modulus one to equal the average. The square identity gives the same rigidity from the first two moments. In the operator version Schur's lemma supplies the scalars. These criteria do not construct the tests or choose a generic member of the packet.

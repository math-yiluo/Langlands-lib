# Corrected heights in the original real face weight

`CorrectedHeightStatement` gives a spectral formula for `RealJData.arthurFaceWeight`. It uses the product calculation in J. Arthur, *The local behaviour of weighted orbital integrals* (1988), pp. 247–249, (5.4)–(5.7) and Lemmas 5.3–5.4, with the original projected coefficients of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.3 and II.1.5. This is the chamber calculation before identifying norms of representation vectors in unipotent coordinates.

For a real group element $g$, a point $p$ of the twisted Levi space and a logarithmic perturbation $H$, `RealJData.correctedHeight` is the vector
$$
Y_P=H_P(g)-\frac12\sum_{\alpha\in\Sigma_P}
\log |e^{\alpha(H)}-e^{-\alpha(H)}|\,\rho^{\rm Art}_p(\alpha).
$$
The sum counts each distinct restricted positive root once. The sign and the half come from multiplying $e^{-i\Lambda(H_P(g))}$ by the root product at $i\Lambda/2$. The hypotheses are collinearity of the geometric coroot tests and the unique decompositions into positive multiples of indivisible roots at all three levels of projection.

Fix a face $Q$ and write $U$ for its Levi roots. For any common translate $z$ put $h_S=z+Y_{Q\cup S}$. Then $e^{-i\Lambda(h_S)}$ is a smooth family for $U$ and its value at zero is the original Levi sum in this face. In particular, if $n$ is the relative dimension for $U$ and $\Lambda$ is regular for that system, the weight is
$$
\frac1{n!}\sum_{S\in\mathcal P_U(M)}
\frac{(-i\Lambda(h_S))^n}{\theta_S(i\Lambda)}.
$$
Thus a common translation may depend on the perturbation and the group element. The identities hold algebraically with the total logarithm convention even at a zero base. The orbital limit uses regular perturbations and does not substitute zero into a singular factor.

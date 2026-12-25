# Proof of the incident mass ratio

`Langlands.Endoscopy.Tempered.discriminantMass` proves
`DiscriminantMassStatement`, the conversion to common frame coordinates
for the regular orbital comparison in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.

Write the self-dual measure for $\psi\circ\gamma$ as $\kappa\,db$ by
`selfDualMeasure_eq_smul`. Keeping the stabilizer measure and the
compatible quotient measure unchanged, `DiscriminantMass.changeMeasure`
replaces the mass coefficient $v$ by $a=v\kappa$. This choice precedes
any choice of a limiting point or lattice.

Every group element acts linearly. To prove additivity and homogeneity,
pair each proposed identity with all vectors $gz$. Invariance makes both
sides equal, and surjectivity of the action and nondegeneracy of $\beta$
then imply the identity. Thus the points on the square ray belong to
`frameDilationLocus` by the two covariance hypotheses.

For each specified $x,L$, `incidentWeight` now yields
$$
 \kappa\,db(C_x^{-1}L)=\sqrt{|D|_F}\,\mu_\beta(L).
$$
Both volumes are positive and finite because $C_x$ is injective and
both subgroups are compact open. After passing to complex coefficients,
dividing $a$ by $q=\mu_\beta(L)/db(C_x^{-1}L)$ gives the claimed ratio.

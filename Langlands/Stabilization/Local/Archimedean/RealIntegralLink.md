# Compact composition and the ordinary weighted link

`RealIntegralLinkStatement` gives the formulas of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.5.12 and
IX.5.13(5), pp. 1082–1084, in the finite Levi interval of a `RealIntegralNode`.
It uses the linearity of the common subtraction by compact constant terms.

`RealInvariantRows` records the ordinary maps $\phi_L^G$ into the real
almost compact invariant quotients. They are zero off the order relation and
on the diagonal give the inclusion of compact classes. The extensions
$I^L_M(\delta,\cdot)$ to the almost compact spaces must satisfy the defining
invariant recursion on compact tests. Thus their compact restrictions are
computed by the normalized `WeightedAmbient.J` minus the proper lower terms.
The extensions, constant terms and their compatibility are hypotheses.
`ordinary` implements the subtraction on representatives. `theta` applies
the compact recursion to the ordinary maps.

* Fix a least element $m$ and give the rational maps $\psi_L^G$ and operators
  $Q_L$ representing $\theta_m^{\mathrm{rat},L}$. Assume $Q_m$ is the identity
  and relation IX.5.12(2) for each ambient group, with the entries outside
  the interval understood to be zero in the intended application. Then the
  compact theta at $m$ is the sum over $L$ of $Q_L$ applied to the compact
  rational theta at $L$.
* `ordinary` agrees with the restriction of $I$ along the compact inclusion.
  The compact weighted integral of IX.5.13(1) equals the sum over $L$ of
  $I^L_M$ evaluated at the compact theta for $L$.

On tests, `rationalTheta` denotes the subtraction with the indicated input
row, whether ordinary, rational or weighted. Both identities also hold on
the linear representatives used to compute the quotient maps. Independence
of representatives on arbitrary tests is the separate descent problem of
IX.5.14. The formulas here use the same representatives throughout.

# Central equivariance of real epsilon

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.8.2 (6), printed pp. 1114–1115, and IX.8.3 (1), printed
p. 1117, deduce equivariance from the differential equations. The
reference to 8.1(6) following IX.8.3 (1) is read here as IX.8.2 (6),
the displayed equation for the defect.

`RealKData.Torus` describes the orbital data on one component in
coordinates $X\mapsto\exp(X)\eta$. This is a chart interface. Its
regular open set in the ball of radius two, the family of orbital
distributions, the transfer presentations and the Harish-Chandra symbols
are data. Each presentation must transfer to the embedded generator at
the same point. The functions `ordinary` and `endoscopic` evaluate the
invariant integrals of `RealDefectLink` there. Their difference in the
order endoscopic minus ordinary is `difference`. The type `Z` indexes
central operators acting linearly on the ambient classes and by their
restrictions on the Levi classes.

`Equations` assumes smoothness and the two systems in the form used
from IX.2.5. Their diagonal operators are actual polynomial differential
operators with the same symbol $hc(z)$. For every larger Levi the
remaining rows $I_i,J_i$ are inputs. They agree on the chart by
induction and their common operator is local on the chart. Under these
conditions `RealEpsilonCenterStatement` first gives
$$
 \varphi_{zf}=\partial_{hc(z)}\varphi_f
$$
for the difference, including at pairs where the two bottom rows need
not agree.

For the second conclusion assume such charts cover the regular
generators and `Radial` holds, meaning the restricted centre acts on
ordinary Levi orbital values by the same polynomial derivatives.
With separating orbital evaluations, the component link and existence
of compact corrections as in IX.8.3, the map `RealKData.epsilon`
satisfies $\epsilon(zf)=z_{\tilde M}\epsilon(f)$. No global smoothness
of arbitrary extensions of orbital values off the chart is required.

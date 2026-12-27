# Measured Jordan orbits in the two presentations of real elliptic transfer

Fix a point $z_0$ of the real norm-one torus with zero imaginary part. Let $A,B$ be quotient measures as in `RealConeOrbitalTransfer` on the two Jordan orbits at $x=\operatorname{Re}z_0$, with signs $+1,-1$ respectively. Write $s_A,s_B$ for their nonzero chart masses and $O_A,O_B$ for the corresponding orbital integrals. For a presentation $D$ and an argument $b$ of its test functions, `Presentation.measuredEndpoint` pairs $pO_A+mO_B$ with the functional $g\mapsto c\,D.\mathrm{read}(g,b)$.

## Change of presentation

Take $d$ a real nonsquare, a smooth auxiliary character $\rho$, $\chi$ satisfying `IsChi`, and $\theta$ with $\mathrm{rootParameter}(\chi,y)\theta(\mathrm{hilbertMap}(y))=1$ for every quadratic unit $y$. Choose a pair of arguments in the fibre product `auxiliaryPullback d` for each regular row and one pair $b$ for the endpoint. The two entries in each pair project to the same torus point. Let $M$ be the comparison character `auxiliaryMu` at $b$.

`orbital_comparison_iff` identifies simultaneous finite interpolation for the root-cover rows and endpoint $(p,m,c)$ with that for the auxiliary rows and endpoint $(pM,mM,c)$. It uses the same regular orbit measures on both sides. This algebraic equivalence works for arbitrary pairs in the fibre product, with no condition that the common projections equal the row indices or $z_0$, and needs no compatibility of the regular measures. The comparison concerns the values of the sums as defined.

The proof transports target tests by `realTestComparison`, keeping group tests fixed. By `auxiliaryOrbitSum_eq` on group tests and `realTestComparison_apply` on target tests each row acquires the same unit on the two kinds of tests. The endpoint acquires $M$. The characterization of `Interpolates` by finite relations allows both the individual row units and the common endpoint unit to be cancelled. Thus the comparison does not require a transfer existence theorem.

If the auxiliary presentation uses $A',B'$ instead, `orbital_comparison_change_iff` gives the coefficients

$$pM\frac{s_A}{s_{A'}},\qquad mM\frac{s_B}{s_{B'}},\qquad c.$$

Indeed `measuredEndpoint_eq` converts the two measured coefficients into cone coefficients by multiplying by their respective chart masses.

## Interpolation for compatible measures

Suppose the regular parameters form a set $S$ of points with nonzero imaginary part. Take the orbit representative parameter outside the norm subgroup and regular measures satisfying `CompatibleOrbits` for the specified group and torus measures. Use lifts over the indicated regular points and a lift over $z_0$. Put $F=$ `factor μ dt (realLambda a) t` with the pinning parameter $t$ as in `RealConeComparison`. For $K=c w F$, the criterion in either presentation is

$$p=K/s_A,\qquad m=-K/s_B,\qquad c=0\ \text{or}\ z_0\in\overline S.$$

In `root_orbital_iff` the weight $w$ is `liftSign` at the root lift. In `auxiliary_orbital_iff` it is $\rho(y)$ at the auxiliary lift $y$, under the character hypotheses above. These follow by applying `rootRows_iff` and `auxiliaryRows_iff` from `RealConeComparison` after `measuredEndpoint_eq` and dividing by the nonzero chart masses.

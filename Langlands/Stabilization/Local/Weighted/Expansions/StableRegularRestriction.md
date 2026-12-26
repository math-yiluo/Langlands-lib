# Stable restriction on strongly regular support

`StableRegularRestrictionStatement` gives the reduction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.2.8, printed pp. 339–341. Write $X,M$ for the source and its Levi and
$H,R$ for their models. In the application $H$ is untwisted. The implication
uses the indicated comparison data for a pair of systems $B,B'$ such as
the systems in the two recursions. Regular stability of the model, used in
(ii), is a hypothesis as in III.1.1(2), printed p. 314.

`regularStableGeom` is the intersection of the subspace of Levi
distributions on ambient strongly regular support with the annihilator of
the Levi stable kernel. `StableRegularRestriction` uses the following data.

* `ordinary` supplies the quotient and proper Levi diagrams of III.2.7
  for the invariant terms. `classes` identifies the rational representatives
  of each strongly regular stable Levi class with those of a model class,
  with the conjugacy, measure, character and discriminant comparisons of
  `RegularOrbitMap`.
* `index` pairs the nonidentity elliptic parameters in the two stable
  recursions. `centers` presents their center indices and identifies the
  kernels of the two maps on center quotients as in III.2.8(3). Here the
  Levi index is one on both sides. The coefficient of the corresponding
  term in the subtracted sum is the reciprocal of the ambient index.
* `square` is compatibility of transfer with restriction on the invariant
  quotients. `lower` is restriction for the smaller stable integrals on
  the specified inputs. These integrals are evaluated on stable geometric
  distributions, so the condition compares their values when the two
  inputs are related by the transpose of Levi restriction.

The conclusion first identifies the pushforward of each regular stable
Levi row and the matched coefficients. With $D$ and $P$ denoting test
restriction for the ambient space and Levi respectively, it gives
$P^*v$ in the model regular stable subspace and the identity
$$
 S^X_M(v,Df)=S^H_R(P^*v,f).
$$
The identity uses the chosen Haar coordinates and the normalized orbital
integrals of `OrdinaryRestriction`. Given also the ambient product chart
of `StableTestLift`, regular stability with the measure lines descends from
$H$ to $X$. The chart, parameter matching, transfer diagrams, smaller-group
induction and model stability are external to this implication.

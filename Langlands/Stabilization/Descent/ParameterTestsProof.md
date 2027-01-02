# Testing ordinary prenorm parameters

`PrenormParameters.parameterTests` proves
[`ParameterTestsStatement`](ParameterTests.md) from
[`ParameterEllipticityStatement`](ParameterEllipticity.md) and
[`CentralCharacterStatement`](CentralCharacter.md). The coordinate tests
hold for every positive parameter. Only the last comparison starts from a
rational semisimple point. The references below are to Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2 (2016),
`moeglin-waldspurger-2016-twisted-stabilization-2`.

## The fixed centre and the exceptional locus

By `Comparison.phi_mk`, the image of a positive parameter $p$ has
representative `C.pair p.val`. Its torus point is $\mu_p$, and
`omega_eq_value` identifies the Weyl elements by their underlying
automorphisms. Choose a torus lift $t$ of $\mu_p$ by surjectivity of the
conorm. Then $(t,[1])$ presents this point by `Model.present_mk`.
The root criterion in `ParameterEllipticityStatement` applies to this
presentation. By `Model.norm_apply`, the test on $t$ is exactly
`OrbitRoot.active` at $\mu_p$, with value $-1$ in type 3 and $1$ otherwise.
Thus `fixedCentre_eq` identifies the root kernels and the fixed vectors
for $\omega_p(\sigma)\sigma$. The representative criterion in the same
input gives the desired ellipticity equivalence (VII.1.1, pp. 749–751).
This is the fixed-centre test, with the archimedean distinction of
VII.1.4, p. 757, between conditions (4) and (5) of VII.1.2.

In the other order, $(1,[z])$ presents the conorm of a central point $z$.
Every origin admits such a lift. By `Model.base_apply` the corresponding
point $m$ is fixed precisely when
$\sigma m=\operatorname{centralTwist}(D,\sigma)m$.
This proves `fixedOrigin_iff`. A geometric lift of any Weyl element
conjugates the image of $z$ to itself. By `Carries.represents` and
uniqueness of the represented torus parameter, the Weyl element therefore
fixes $m$. If one representative of the class has this point,
`Pair.mu_of_class_eq` gives the same point on the chosen representative.
Conversely that representative itself witnesses membership in
`centralClasses`. This argument uses no restriction on the cocycle.

`reindex_pair` transports both this equivalence and the two coordinates
of the representative by equality induction. Applying it with target
`P.source` gives the exceptional test by adjoining `I.X.Particular`
(VII.3.3, p. 790).

## All finite places outside the specified set

Let $q$ denote the transported pair and $r$ a restriction at such a place.
For (nr1) and (nr2) of VII.1.6, pp. 760–761, `good_iff` identifies the
values tested on all representatives of the restricted class with those
obtained from all presentations of all Weyl translates of $r_T(q.\mu)$.
Indeed, `Chambers.transport` sends `r.onPair q` to a pair with the prescribed
translate as its point. Local constancy of the Galois action on each Weyl
element makes this transport available. The two pairs are related with
identity corrections, hence have equal classes. In reverse,
`Pair.classOf_eq_iff` supplies a Weyl element carrying the restricted point
to the point of any given representative. Both directions retain the same
root and the same test for the extra sign in types 2 and 3.

Under these root conditions `Outside.Criterion` supplies the level
comparison of VII.1.6 (i)–(ii). `LevelChart.integral_iff` and
`LevelChart.inertial_iff` evaluate its two tests on `r.onPair q`.
The shift is trivial for a restriction (VII.1.4, p. 757), so `level_iff`
obtains membership of $r_T(q.\mu)$ in the integral orbit and membership of
$r_W(q.\omega(r_\Gamma(\sigma)))$ in the connected centralizer Weyl group
there for every inertia element $\sigma$. This is (nr3) and the form of
(nr4) before positive normalization. `GoodLevel` already implies `Good`,
which allows the use of the criterion in the forward direction as well.

## Adelic characters at a rational class

For a rational semisimple point $a$, `J.ordinary` and `J.classes_mk`
identify the transported ordinary parameter with the value of the
injection in `withClasses` at the orbit of $b=J.\mathrm{point}(a)$.
In `rational_iff` the ambient twisted-centre condition is unchanged.
For the other condition, both the group of the parameter and the connected
centralizer of $b$ are affine. `center_hasClosedRepresentative` gives
closed representatives of their centres, so the first part of
`CentralCharacterStatement` tests each restriction at all places.
At each place `RationalComparison` gives an equivalence of central points
preserving the two character values. Evaluating on an inverse image gives
triviality of the pullback from triviality of the associated character.
Evaluating on a direct image proves the converse. This compares the
conditions of VII.1.2, p. 756, VII.1.9 (3), p. 768, and VII.3.7 (4),
p. 794, without any assumption on the support of a coefficient.

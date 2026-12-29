# Adelic tests for the three twists

`HeckeTwistChartStatement` concerns a Hecke stage `X` over a number
field, an adelic twist `T` of its group, a system `K` of adelic levels
and an adelic discrete model `M` of `T`. The structure morphism of
the group is affine and locally of finite type.

## Algebraic presentations

`HeckeTwistChart.Presented` asks for a group scheme isomorphism \(e\)
intertwining the automorphism of `T` with one of the following twists.

* On \(\mathrm{GL}_n\), \(n>0\), use the pinned inverse transpose.
* On the special orthogonal group of the binary plane of parameter
  \(d\in F^\times\) with \(m\) hyperbolic planes, use an automorphism
  whose action on rational points is conjugation by a rational isometry
  of determinant \(-1\).
* On \(\operatorname{Res}_{E/F}\mathrm{GL}_n\), \(n>0\), for a finite
  extension \(E/F\), apply an involutive \(F\)-automorphism of \(E\)
  followed by the pinned inverse transpose. This includes the quadratic
  extension with its nonidentity automorphism.

An isomorphism allows the group of `X` to have its own coordinates.
`Presented.inverts` pulls the inversion identity back along \(e\).
The split calculation uses `Pinned.theta_centre`. The last two
calculations use the rational exponents \(2\) and \(n\) of
`HeckeOrthogonalPower.killed` and `HeckeWeilPower.killed`.
Connected reductivity comes from the discrete model and transports
across \(e\).

## Choices and conclusions

`Choices` puts the central test subgroup inside the canonical positive
split centre. The automorphism used on Hecke tests agrees with the
adelic action of `T.theta`. The infinite compact subgroup is the same
on both sides and is invariant under the infinite action in both
directions. The systems of local levels also agree.

The conclusion supplies `X.TestChart T K` and inversion on the positive
split centre. Every fixed point there has logarithm equal to its
negative, hence zero. The logarithm is injective there. Consequently the
central test subgroup, already fixed pointwise by the Hecke datum,
is trivial, as is its character. The invariant height space `M.A` is
subsingleton. Preservation of the finite adelic factor follows from
naturality of the infinite projection, whose kernel is the finite
factor.

The equivalence from Hecke tests to `T.Test` preserves their values.
For each test there is a finite set of finite places such that every
enlargement \(V\) contains `X.V`, the test belongs to `X.Level V`,
and its image satisfies `IsUnitOff K.L V`. The latter condition
expresses the test as a function of the infinite component and the
components at \(V\), multiplied by the indicator of the prescribed
compact open subgroups elsewhere.

This is a derived comparison of domains for Arthur, *The Endoscopic
Classification of Representations*, §3.2, pp. 134–137, and Mok,
arXiv:1206.0882v5, §4.2, pp. 88–90, with the tests used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.8.1 (2), p. 1241. It makes the choice of central subgroup
explicit and uses no spectral identity.

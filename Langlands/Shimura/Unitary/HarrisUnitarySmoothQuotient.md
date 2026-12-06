# Smooth right translation and group cohomology on the norm-one group

The norm-one subgroup is closed in the units of the product matrix algebra.
The equation \(u\sigma(u)=1\) is closed because multiplication and the
finite-dimensional real-linear involution are continuous. The exponential
closed-subgroup construction in
`Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup` gives its
real manifold structure with the inherited topology.

`harrisUnitarySmoothQuotient` comprises the complex functions on
\(\Delta\backslash G^1\) that pull back to smooth functions on \(G^1\)
in these charts. `harrisUnitarySmoothRightAction` acts by
\(R(g)f([x])=f([xg])\). Restriction gives the action of \(K_c\).
`IsHarrisUnitarySmoothQuotientDifferential` asks for the derivative of
this action at the identity, tested pointwise along the matrix tangent
curves in `IsHarrisUnitaryTangent`.

`HarrisUnitarySmoothGroupCohomologyStatement` takes a discrete cocompact
\(\Delta\) in the norm-one group of a Harris signature with \(n>1\).
It asks for the complexified Lie action by the indicated derivatives
and a linear equivalence
\[
H^i(\Delta;W) \simeq
H^i(\mathfrak g^1,K_c; C^\infty(\Delta\backslash G^1)\otimes_{\mathbb C} W).
\]
The action on \(W\) comes from an actual finite-dimensional \(G^1\)
representation with its differential. The left side uses the restriction
to \(\Delta\) and the right side uses the restriction to \(K_c\).

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., Chapter VII, §2,
printed pp. 139–142, gives the smooth comparison by induction and
relative Lie algebra cohomology. For the induced function satisfying
\(f(\delta g)=\rho(\delta)f(g)\), the change of variables
\(F([g])=\rho(g)^{-1}f(g)\) descends it to the left quotient.
Translation by \(h\) sends \(F([g])\) to \(\rho(h)F([gh])\), giving
the diagonal tensor action used here. See VII.2.3(1)–(3) and VII.2.7.
The norm-one real group is the
product of the unitary groups of the Harris matrices. The compact
subgroup on the right is the intersection with the Harris stabilizer,
as in the homogeneous-space description of Harris–Taylor, §III.1,
printed p. 92.

`harrisUnitaryExp_adjoint` identifies the exponential of an adjoint translate with the conjugate of the exponential in the multiplier-one group.

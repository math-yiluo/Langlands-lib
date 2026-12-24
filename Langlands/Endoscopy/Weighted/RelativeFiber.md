# Descent on the inner quotient with independent compact subgroups

`RelativeFiberStatement` applies the [relative weight](RelativeWeight.md)
and the [parabolic contribution](RelativeParabolic.md) to the separation
in Arthur, *The local behaviour of weighted orbital integrals*, §6,
(6.1)–(6.2), pp. 250–252, for the modification of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. It supplies the fiber expansion occurring in
[`MovingOrbit.Outer`](OuterFiber.md). It is a conditional statement. This
module does not construct the geometric inputs or prove the reduction.

Work over a nonarchimedean local field of characteristic zero, with the
positions avoiding $S$ dense in the parameter torus. The ambient twisted
space carries a moving orbit $P$, with unit test, and a unitary character
trivial on the level of the test. Let $j:D\to G$ induce a topological
isomorphism $q$ onto a subgroup $H$ of $G$. Use an equivariant closed
embedding of the twisted space of $D$ into the ambient space. The height
pair $C$ satisfies `RelativeHeights` for $j$, and the inner subgroup $A$
is contained in $C.M$. Fix a measure $\sigma$ on $A\backslash D$.

Require root systems $R',R$ with respective Levi spaces $b\subseteq a$,
with the ambient walls refining the restricted centralizer walls, and
positive orthogonal negatives of both height systems. Choose face sections
and compatible modifications `ProjectsRoots` with parameters $ct(h)$ and
$t(h)$. In general position near one the ambient weight on the support of
the test must be the modified weight of the ambient height system.

For each ambient face $Q$ and each supporting Levi space $L$ take
`RelativeRaoFace` at $Q$ and the selected centralizer face $V$. It requires

* parabolic measures $J$ on the centralizer with right quotient measure
  $\sigma$, the laws `OnFace` for the two heights, and triviality of the
  restricted character on the radical,
* a Levi orbit $W_0$ with the induced character and stabilizer containing
  the left subgroup of $J$, and a parabolic motion with right invariant
  Levi Haar measure, [Rao geometry](RaoCover.md), the matching generic
  point, and a component comparison to the left quotient measure of $J$,
* in general position near one, the point comparison to $P$, Levi control
  at the image in the centralizer, the scalar identity with the commutator
  Jacobian, and the retained weight identity on the Levi.

These data are chosen before the outer representative $g$. The smaller
orbit test can vary because `RaoGeometry` only uses its point, scalar and
weight. The induced character is locally constant and trivial on the
unipotent radical of the smaller motion by contraction. `RaoCoverStatement`
then supplies the cover for every Schwartz–Bruhat test on the Levi.

The conclusion gives, for each $g$, a function in the complex span of
`parabolicTerms` for $A,\sigma,P.\delta$ agreeing near one in general
position with the fiber of the ambient integrand, as functions on the
whole inner quotient. Indeed each summand of `RelativeExpansionStatement`
gives a parabolic term by `RelativeParabolicStatement`. The descent
coefficients and $\omega(g)$ are independent of the shift. Finiteness
allows all the generic equalities to be used at once. At zeros of the
unit test the equality holds without the ambient weight identity.

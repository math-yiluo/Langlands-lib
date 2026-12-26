# Test functions and cosets under the exponential

`Exponential.exponentialOrbital` proves `ExponentialOrbitalStatement` in
`Langlands.Endoscopy.Transfer.ExponentialOrbital`. It uses only standard axioms.

## Transport of tests

A common construction `transport` restricts a test to a closed subspace,
pulls back by a homeomorphism, and extends by zero from an open subspace. It
uses `SchwartzBruhat.restrictClosed`, `Hecke.TestFunction.pullback` and
`SchwartzBruhat.extendZero`. Extension by zero needs the larger space to be
Hausdorff.

For the source, apply this to the exponential, with $U$ open and $V$ closed.
A finite basis identifies the module topology on the rational Lie algebra
with that on a finite product of copies of the field. This gives the
Hausdorff property used for extension by zero. The private lemma
`centralizer` uses equivariance and injectivity of the chart to identify the
full group centralizer of $\exp X$ with the Lie stabilizer of $X$: $g$ fixes
$\exp X$ exactly when $g^{-1}$ fixes $X$.

For the target, apply `transport` to the inverse homeomorphism, with $V$ open
and $U$ closed, to get a test $s$ on the group downstairs. Its extension to
the auxiliary group uses a weight `Lift.weight` on central translates of the
open set $W$. It has value $\chi(c)^{-1}$ on $cW$ and zero off the union of
these translates. The overlap condition of `Lift` makes this well defined
(`Lift.on_translate`). The kernel of the projection is the image of the
center of the extension, so the union of the translates is the entire inverse
image of the clopen group chart (`Lift.translate_iff`). Hence the weight is
locally constant on each open translate and on the open complement of that
inverse image (`Lift.weight_local`). Translation by a central element
multiplies the weight by the inverse character (`Lift.weight_left`). The
lifted test in `Lift.liftTest` is the weight times $s$ composed with the
projection. It satisfies the central character law of the test space. Its
support projects into the compact support of $s$, and on $W$ the weight is $1$,
so the lifted test has the prescribed values there.

## Orbital integrals

The private lemma `integral_same` identifies integrals over left quotients
by equal subgroups with equal measures. It does so by evaluating both
integrands on representatives $g$ of the cosets. For the source the trivial
character makes the weight of `weightedOrbit` equal to $1$. For the target
the action of $g$ keeps the chosen lift in $W$ and covers conjugation on the
projection. The assumed equality of the neutral subgroup with the full
centralizer then identifies the two quotients. In each case the integrand at
$g$ is the Lie test at $g^{-1}\cdot X$, by the equivariance of the chart.

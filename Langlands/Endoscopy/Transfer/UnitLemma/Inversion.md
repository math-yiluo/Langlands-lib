# The inversion twist and the unit transfer sum

`InversionUnitStatement` specializes the unweighted matching relation of
Mœglin–Waldspurger I.2.4 and the units of I.6.4 to coordinates for the
split one-dimensional torus with inversion, trivial character and trivial
endoscopic group. This calculation is derived from the rational class and
unit computations in `Weighted.InversionClasses`. It does not use the
weighted group fundamental lemma.

## Hypotheses in coordinates

Take a nonarchimedean local field of characteristic zero and odd residue
characteristic. `InversionData B U V` specifies a multiplicative identification
of rational points with $F^\times$ carrying the hyperspecial level onto
$\mathcal O_F^\times$ and the twist onto inversion. The source Lie algebra
has dimension one with adjoint differential $-1$, and the norm chart has
moving determinant two. The target and auxiliary group coincide with identity
twist, a single rational point and zero Lie algebra. Every source point is
regular and related to the target, which is strongly regular. The source
neutral stabilizers are trivial. Both levels are hyperspecial and the
compatible measures give mass one to each neutral stabilizer. The factor is
normalized to one at a reference pair and the supplied relative factor to
that pair is trivial. These are explicit hypotheses on a realization in the
transfer framework. The statement does not construct the group schemes,
norm chart, or the geometric splitting and cohomology terms.

## Evaluation

The action in these coordinates sends $p$ to $p/x^2$. The full stabilizer
has order two and the rational classes are the four square classes. Exactly
two contain units. Their neutral integrals are one, since the preimage of
the level is a translate of the level, and the component divisor gives
$1/2$ for each full integral. The other two classes give zero. Both the
twist coefficient and the square root of the source discriminant are one
because two is a unit. The raw factor on the entire row is one. The target
quotient has mass one, so both the stable unit integral and the transfer sum
are one for every choice of representatives. The conclusion includes
`Spherical.UnitMatches` with the given `Factors` and actions.

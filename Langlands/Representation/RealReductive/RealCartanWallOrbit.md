# The Weyl orbit restricted to a real root wall

Given a normalized triple for a real root $\alpha$, `wallReflectionRoot`
transports its root vectors and coroot into the complex Cartan chart.
Membership in the two weight spaces follows by complexifying the real
bracket equations and applying the chart Lie equivalence. The coroot
value is two because the root is real.

Write $s$ for this reflection. Since `cartanSliceWeylRate` uses $w^{-1}\nu$,
`wallPartner` acts on the indices by $w\mapsto ws$. It is involutive.
The coroot value `wallNormalExponent` changes sign under this permutation,
and is nonzero for an injectively indexed orbit.

`wallOrbitWeight` restricts the rate to $Z=\ker\operatorname{Re}\alpha$.
For a theta-stable Cartan and an injectively indexed orbit,
`wallOrbitWeight_eq_iff` identifies its fibers. Given equal restrictions,
the difference of the two weights is a multiple of the complex root.
Indeed, its coefficient is half the difference of the coroot values, as
one sees on $z+tH$ using `splitWallChart` and then by complex linearity.
[ReflectionRootLine](../../Algebra/HarishChandra/ReflectionRootLine.md)
now gives equality of the indices or right multiplication by $s$.
Conversely, reflection leaves the restriction unchanged since the real
root vanishes on $Z$.

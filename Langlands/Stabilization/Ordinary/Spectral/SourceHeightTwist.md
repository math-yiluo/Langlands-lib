# Unitary twists and the height decomposition on source tests

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
defines the spectral support condition on p. 62, restricts to a height
class on pp. 63–64 and uses equivariance under twists on p. 65. Here is
a sufficient condition for the finite decomposition on p. 64 which also
allows torsion in the height quotient.

Write \(Q\) for `SourceHeightQuotient C`. For a scalar function \(d\)
on \(Q\), `sourceHeightScale` is multiplication by \(d\) evaluated at
the height class. First take the finite sum of the cuts weighted by
\(d\) over the classes meeting the support. Evaluation at a point kills
every term outside its own class. This gives linearity even though the
finite set in the definition depends on the test. `sourceClassSlice_scale`
shows that on the lift chosen for a class \(q\) the action is scalar
multiplication by \(d(q)\).

`SourceTwistStable C hα outside` requires that precomposition of each
outside form with each unitary height twist give an element of the linear
span of the outside forms. Thus the common kernel is invariant under
such multipliers, since evaluation at any test in that kernel vanishes
on the whole span. Given two distinct classes, apply
`TwistedElliptic.exists_hom_circle_ne_one` to their difference to obtain
a circle-valued character distinguishing them. This establishes the
hypothesis of `sourceSpectralTests_eq_iSup` and proves
`sourceSpectralTests_eq_iSup_of_twist`.

The stability hypothesis concerns all circle-valued characters of \(Q\).
The exponential twists in the displayed formula on p. 65 are trivial on
torsion. In applications with torsion the hypothesis calls for a check
of the additional twists as well.

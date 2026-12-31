# Computing class masses from unipotent factors

`MeasuredOrbit.LiftSum` is a form of the invariant coefficient identity
at one orbital label. It uses the factors of measured bounded lifts from
the fixed coefficient system. Write \(b(c)\) for such a factor, taken as
zero at weight zero. The contribution of a simultaneous rational class
\(c\) is

\[
  \frac{w(c)b(c)}{u(c)n(c)} .
\]

Here \(w\) is the semisimple weight, \(u\) the order of the central-unit
stabilizer and \(n\) the order of the rational component stabilizer of the
local unipotent class. The two divisions come from James Arthur, *A stable
trace formula I. General expansions*, (2.4), pp. 27–28, and (2.6), p. 30.
`LiftSum` requires the sum of these contributions to equal the invariant
elliptic coefficient. It also requires finiteness of the set of semisimple
images of classes with \(b(c)\ne 0\).

For an admissible label, `ClassLift.realized_term` realizes the displayed
contribution as a row mass. The row comes from ordinary descent for
measured Jordan products. Unipotent raw projection identifies its factor
with the given one on that lift. Equality of realized masses over the
semisimple image at nonzero weight then yields `LiftFactors.classMass`.

Assume a `SystemCover`, providing a measured presentation with system
inputs on each fibre admitting a bounded representative. Two class mass
functions coincide since each nonzero weight class has a lift and hence
a realized row. At weight zero both functions vanish. Under agreement of
masses the factor function exists by choosing these lifts, and it is
unique by cancelling the two nonzero stabilizer orders and the weight on
each contributing class.

The support of the displayed contributions equals that of the factors.
For every semisimple image in the latter support, a lift of a contributing
class gives a finite fibre by local unipotent finiteness. A finite union
therefore proves the converse to finiteness under projection.
`SystemCover.massData_iff` combines these results. Given the cover and
unipotent raw projection, `MassData` is equivalent to admissibility,
agreement over the semisimple image at nonzero weight, and `LiftSum`.
This is a criterion for the regrouping in *A stable trace formula II.
Global descent*, (1.4), pp. 12–13. The invariant coefficient identity
remains an input.

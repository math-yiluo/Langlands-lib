# The induced lift in the coordinates of a selected pair of covers

`DiagramLieData.BarredCoordinates` records how the integral tori in a Lie
diagram are identified with those of a row of `EllipticRootFamily`. The
maps are the ambient inclusion, the simply connected covering map and the
placement of the induced group. The data also identify ambient and induced
coroot sets, give preimages of the ambient coroots under the cover and
compare the star actions on the induced group.

The diagram identity `g (e y) = f y` gives the restriction to the covering
torus. Since `f` is injective, the covering map `j` is injective as well.
If `e y` is an ambient coroot, its image in the row is `j` of a coroot.
Injectivity identifies that coroot with the coordinate of `y`. This proves
the root condition in `DiagramBarredLift` before restricting to a Levi.

For a representative \(s z\) of the selected lift, `parameter` evaluates
it on the original lattice and `lift` constructs the resulting `BarredLift`.
For a chart with its own parameter, `point` expresses that parameter in the
row's coordinates. Suppose its value \(t\) has the selected class modulo the
fixed ambient centre. Choose \(s w\) representing this class. Then
\((s w)^{-1}t\) belongs to the fixed ambient centre, hence to the fixed Levi
centre. Multiplication by \(w\) puts \(s^{-1}t\) in the fixed Levi centre.
Using this element in `liftAt` recovers the original chart parameter exactly.

`PinnedRootCoversProof.barredCoordinates` constructs the coordinates for
every common index and pair of covers `Q` in an unramified pinned family.
It uses the Lie diagram of `PinnedRootCoversProof.lieDiagram`, retaining
both group morphisms, the torus maps and root tables. Transport along the
equalities of the pinned data gives the three lattice diagrams. The coroot
formula for the ambient derived cover supplies the preimages, and the
pinning of the induced group supplies the star comparison. The preceding
lattice and representative arguments themselves require no unramified
quotient.

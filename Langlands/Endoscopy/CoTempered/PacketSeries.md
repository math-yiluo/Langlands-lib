# The packet parabolic in compact induction

The lower horizontal operator of AGIKMS, Theorem 6.5.1, acts on induction
from a product Levi. The Weyl integral instead uses subgroups of the
ambient group. `PacketSeries` gives the change of coordinates needed in
Step 1 of the proof (pp. 114–115).

Write \(p\) for the projection of the parabolic onto the product and
\(i\) for its specified section. Inside the ambient group use the image
of \(i\) and the kernel of \(p\). They intersect trivially since \(pi=1\)
as a map, and every element \(x\) of the parabolic has the decomposition
\[
 x=i(p(x))\cdot (i(p(x))^{-1}x).
\]
The second factor belongs to the kernel, which is normal in the
parabolic. These calculations give `split` and determine its projection.
The kernel is closed when the product is Hausdorff, using continuity of
the projection and closedness of the parabolic. The section and the
restriction of the projection are continuous inverses. A representative
normalizing the original section acts on this embedded Levi by the given
automorphism, so `lift` retains the representative itself.

`Parameters` supplies the compact open subgroup's compactness, the
Iwasawa decomposition, agreement of the specified half modulus with the
one computed from the radical, and a family of unramified twists trivial
at zero. The characters are pulled back to the embedded Levi. Reindexing
the resulting parabolic model recovers all the original maps, including
the half modulus. At zero the identity on inducing vectors intertwines
the two Levi actions. `LeviCoordinates.ofReindex` therefore identifies
the two inductions and their Weyl translates.

`maximal` uses the actual GL representation and the residual member
indexed by a packet support element. `maximal_selfMap` applies
`Series.selfMap` to these coordinates. Under the source identification,
applying the transported normalized operator and then the Levi extension
gives the paired packet operator. This comparison at zero requires no
analytic continuation of the chosen family and establishes none.

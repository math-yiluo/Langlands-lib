# The row twist fixes the column-parahoric vectors

Over a nonarchimedean local field with residue cardinality \(q\), write
the rank as \(rd\) with \(r\) rows of width \(d\). The rectangular
parameters are \(z_{h,k}=\zeta^h s q^k\) at zero-based indices, with
\(s>0\) and \(\zeta\) a primitive \(r\)-th root. The column parahoric
has \(d\) consecutive blocks of size \(r\). The Weyl maps use additive
Haar measure giving the integer ring mass one.

For this tuple, take the actual block reversal map
and compose the determinant twist with the Weyl map of the cyclic row
shift. The resulting intertwiner fixes every column-parahoric-fixed
vector in the image of block reversal. The reversal is nonzero and its
Iwahori-fixed image is the span of the decreasing Weyl vectors. In the
same coordinates the row twist sends \(e_w\) to \(e_{wa}\), where \(a\)
is the cyclic row shift.

The proof transports the coefficients of a fixed vector from the actual
matrix indices to the rectangular Weyl model. Membership in the block
reversal image gives support on decreasing rows, and invariance under
the column parahoric gives constant coefficients on left column Weyl
orbits. The column-invariance calculation then gives invariance under
right row rotation. Expanding in the normalized Weyl basis shows that
the coordinate row-shift operator fixes the vector. The compact
evaluation equivalence carries this equality back to the actual induced
functions.

This is the fixed-vector identity behind the cancellation of the row
shift in Waldspurger, *Sur les intégrales orbitales tordues pour les
groupes linéaires, un lemme fondamental*, V.6, printed pp. 871–872,
using the block reversal and determinant twist from V.5, printed
p. 870. The centered specialization there is \(s=q^{(1-d)/2}\)
and \(\zeta=\epsilon(\varpi)\).

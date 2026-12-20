# Surjectivity of the conductor comparison

`Patch.displays_surjective` completes the local calculation of the group of
framed lines for `NormalizationKernelStatement`. For a section $s$ of the
quotient sheaf, `NormalizationUnits.surj` gives two framed lines matching
$-s$ and $s$. Use `Patch.choose_function` to realize functions $d,e$ from
these lines, both congruent to one modulo the auxiliary ideal.

On an open where both lines have frames, the two representing units have
product coming from a unit downstairs, by `NormalizationUnits.lift_ratio`.
Thus `Realizes.local_mul` expresses $d$ as the product of a function from
downstairs with a representative $v$ of $s$, and $e$ as such a function
times $v^{-1}$. Their product descends locally. Injectivity of pullback of
functions guarantees agreement on overlaps and `glue_function` gives
global descent over the affine open.

Consequently the residue of $de$ comes from a lower element differing
from one by a nilpotent. Lift the image of its inverse to a function
downstairs by residue detection and multiply $e$ by its pullback. The new
product descends to $c$ with residue one. On $D(c)$ the factors downstairs
in the local description have invertible product. The first factor is
therefore invertible, so $d$ projects to $s$ there. Its residue is the
required conductor unit.

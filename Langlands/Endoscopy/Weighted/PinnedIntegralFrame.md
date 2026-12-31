# Compact descent from integral torsion in a pinned row

`PinnedArgument.IntegralFrame` retains a rational match, its compact family, a surviving torsion class and a common Levi descent with covers based at that class. This implements the restriction on double classes in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–154. The index of the chosen survivor can be any surviving index of the family. `HitFrame.integralFrame` uses the index of the point meeting the unit up to conjugation.

For each Jordan decomposition $I$ of the given endoscopic point, `integralFrame_iff` identifies existence with `IntegralJordanMatch` at the pinned compact origin in the row normalized by its positive mass.

* From an integral frame, take the numbered twist corresponding to the chosen survivor and the class of the smaller Levi base vector. The lower integral family gives a point in the locus, its ambient Jordan decomposition and the unit condition on its torsion factor.
* From a match with integral torsion, use the row equivalence to write the point in geometric coordinates. Choose a joining frame, construct its compact family using $I$, and use `survivor_of_jordan` to find a surviving twist. The common descent and its covers exist at that index.

`IntegralFrame.position` uses the regularity proved in `PinnedFrameRegular` to turn a compatible covering chart into an exponential position. It requires no extra regularity hypothesis on the Lie vector.

`integralFrame_of_matching` applies the criterion to the common twists of a positioned diagram matching. `integralFrame_of_support` first constructs the positioned matching by `descent_at_position`. This step assumes a regular diagram fibre, an original position with reference endoscopy and ambient regularity, `DiagramPinnedFormStatement` and `DiagramTwistedSupportStatement`. It gives a matching descent and an integral frame for the same decomposition. It makes no claim that the unipotent factor of a matching point meets the level.

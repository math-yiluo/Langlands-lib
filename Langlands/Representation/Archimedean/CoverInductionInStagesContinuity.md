# Continuity of induction in stages on a finite central cover

For the parabolic reduction in Bernstein and Krötz, *Smooth Fréchet
Globalizations of Harish-Chandra Modules*, §11.3, the passage from a Levi
intertwiner to its induced compact-picture map requires continuity in the
smooth topology.

The derivatives of the induced section inherit the intertwiner's norm bound in
terms of the translated Levi derivative coordinates. In each such coordinate,
the ambient directions are conjugated by the Levi compact argument. Expanding
these directions in a finite Lie algebra basis gives joint continuity in both
compact arguments and the source section. The product of the compact arguments
lies in the ambient lifted maximal compact. Currying in the compact arguments
gives continuity for the supremum norms, and the derivative estimate then gives
continuity of the induced map on normalized sections.

At ambient parameter zero, the induced map composes with the continuous minimal
parameter twist and compact restriction. The quotient topology defining the
source compact picture gives `continuous_refinedLeviCompactMap`, which is
packaged as a continuous linear map in `refinedLeviCompactContinuousMap`.

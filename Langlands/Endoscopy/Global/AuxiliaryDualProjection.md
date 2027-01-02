# The central projection for an arbitrary Weil topology

`AuxiliaryDualFibre.projection` combines the matrix inclusion for a quasi-split
z-extension with a central dual projection trivial on that inclusion. This is
an intermediate result for the common auxiliary realization. Here the Weil
group need not be separated, so closedness of the inclusion into the full
Weil pullback is unavailable.

The proof chooses the pinned model and a matrix inclusion by the construction
in `ZDualProof`. It then changes both global and local Weil group topologies
to the discrete topology. The datum pulls back along the identity homomorphism
from the discrete group. The realization and matrix inclusion use the same
matrices and algebraic maps as before. In this topology `ZDual.realization`
gives the closed inclusion required by `Realization.zDualProjection`. The
resulting projection kills the original matrix group by the kernel identification
`ZDual.sourceEquiv`.

All the equations defining the central projection remain valid with the initial
topology. To prove continuity, first restrict to the identity fibre. This gives
continuous coordinates since the inclusion of that fibre into the discrete
Weil pullback is continuous. The naturality condition gives a splitting on
which the projection is trivial. By the cocycle equation, a point has the same
image as its identity-fibre factor obtained by dividing on the right by the
splitting. This factor depends continuously on the point in the initial
topology by continuity of the original Galois projection and of the splitting.

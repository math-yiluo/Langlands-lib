# Measured transfer at a shifted exponential row

This module combines the transfer-factor comparison and the descent of
integrals at the same twist in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§4.3–4.4 and 5.4.

`ExponentialPosition.Transfer` uses the torus placement in the original
Levi, its matched pinning, the root conditions, the reading of the original
factor on the exponential row and the integral data on the pinned adjoint
group. `matched` specializes the resulting single-factor comparison to the
actual refined points. The chart and the exponential row use the same
covering coordinates. The Lie base factors in `Reading.scalar` therefore
cancel. `base` identifies the scalar in the measured presentation with the
original multiplier at the initial rational exponential, using both extension
data.

`weighted_groups` chooses normalized measures from the expansion at each
twist. The integral and factor identities give a decomposition for each
class label, and `groups_sigma` combines them over the disjoint union of
the face sets. Each measured face retains its scalar multiplied by the
initial group multiplier and by the reciprocal of the number of surviving
twists. No normalization of the multiplier to one is used here.

For `transferred_zero`, the rational chamber, unramified lower torus,
ramified source torus and neutral-root condition give the shifted
cancellation theorem for these same data. Both conclusions assume
the original ambient integral formula, neutral conjugacy, and the
specified families of positions and transfer data.

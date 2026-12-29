# Compact sets of labels for the two link expansions

`Twisted.twistedBounds` proves [TwistedBoundsStatement](TwistedBounds.md).
It gives a parameter version of the exterior comparison in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4(4)–(5), pp. 976–977. The compact sets lie in the common
label space. Their inverse images in the group need not be compact
modulo conjugacy under the given assumptions.

## Ordinary terms

Of the four properties assumed for the regular hull integral, the proof
uses the support bound. Apply it in each ambient chart with that chart's
factor map. `BoundData.weighted` then bounds the labels of the common
regular points contributing to each uncorrected row $J$. For the
recursion of VIII.1.9(1)–(2), pp. 954–955, let the trivial group act on
the label space and assign to $p$ the singleton $\{P(p)\}$. Disjointness
from the saturation of $K$ now means $P(p)\notin K$. Applying
`CompactSystem.support` gives the compact bound for each corrected row
on each compact test class.

## Endoscopic terms

Fix a test class $f$. For each Levi datum $i$ and ambient central
parameter $j$, apply `StableRowSupport` to the transfer of $f$ at $j$.
Write $\Omega_{ij}$ for the resulting compact subset of the group
downstairs and $Q_i$ for its label map. Take

$$
 K_i=Q_i\Bigl(\bigcup_j\Omega_{ij}\Bigr),\qquad K=\bigcup_i K_i.
$$

Both unions are finite and the label maps are continuous. If $W$ misses
$K_i$, then $Q_i^{-1}(W)$ misses the conjugacy saturation of every
$\Omega_{ij}$ by invariance. For a stable geometric distribution supported
over $W$ each stable row therefore vanishes. In `individual_zero` the
linear extensions used in `AmbientTransfers.individual` agree with these
rows on the stable geometric subspace, so every weighted summand vanishes.

By `LinkData.computes` the compact endoscopic row vanishes on the image
of any tuple supported over $W$ disjoint from $K$. For finite $W$ the
assumed `TwistedLiftStatement` gives such a tuple for every geometric
source distribution supported over $W$. This step uses the given
transfer identity on all those inputs. The presentation in VIII.3.9(1),
p. 969, is stated there for strongly regular support.

## Exterior identity and sign

Use the singleton lift at each common regular point. Outside the union
of $K$ and the top ordinary bound, both compact terms vanish. Pull this
compact union back along the given map from the patching parameters.
The identity in `TwistedLinksStatement` now gives `Epsilon.Away`.

In the endoscopic compact row minus the ordinary one, the bottom term
is the orbital value of endoscopic theta minus ordinary theta. Moving
this term across the equality leaves **ordinary theta minus endoscopic
theta** as the comparison class for the endoscopic minus invariant
defect. This follows from VIII.1.9(3), p. 955, and VIII.4.1(i), p. 970.
The auxiliary function printed after VIII.4.4(5), p. 977, has the
opposite order, as discussed in [WeightedDifference](WeightedDifference.md).

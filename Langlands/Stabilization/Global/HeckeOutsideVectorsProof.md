# Compact averaging and exhaustion of the positive expansion

`heckeOutsideVectors` proves `HeckeOutsideVectorsStatement`. The argument
uses continuity of the action and compactness of the finite level.

Fix a nonzero vector $x$. Its orbit map defines a neighbourhood of the
identity by the inequality $\|\pi(g)x-x\|<\|x\|/2$. The finite level has
compact image in the full adelic group. By `eventually_away_mem`, once
$S$ is sufficiently large, every point in this image which is trivial on
$S$ belongs to the neighbourhood. With the infinite places in $S$, this
applies to the entire subgroup `outsideLevel` of elements trivial on
$S$ with finite component in $K_f$. Indeed, `ofFinite_away` recovers
each such element from its finite component, and `isCompact_outsideLevel`
gives compactness of this subgroup.

Integrate the orbit of $x$ over this compact subgroup against Haar
measure. Commuting the continuous linear action with integration and
using left invariance gives a fixed vector. If the integral were zero,
the integral of $\pi(g)x-x$ would have norm $m\|x\|$, where $m>0$ is the
mass of the subgroup. The norm bound for the integral gives at most
$m\|x\|/2$, a contradiction.

Enlarge $S$ to include the finite exceptions for `CompatibleLevels`.
An outside unit is trivial at these exceptions and lies in the prescribed
levels everywhere else, by the unit inclusions and triviality on $S$.
Its finite projection therefore belongs to the finite level. Thus the
vector constructed above is fixed by all the outside units.

Fix a spectral index $\ell$ and a finite set $V$ of places. Irreducibility
gives a nontrivial representation space for $\ell$. The first assertion
therefore supplies a finite threshold set $T$ for this representation.
Apply the cofinality hypothesis at the datum $E.\mathrm{coord}(\ell)$ with $V\cup T$.
The resulting localization satisfies $P$, selects the datum of $\ell$,
and has the required level inclusions outside its set $S$. Since $S$
contains $T$ and the infinite places, there is a nonzero vector fixed by
the target's outside units. If $\ell$ were inactive, `TensorModel.noFixed`
would force that vector to be zero. Thus $\ell$ is active in this
localization, which may depend on $\ell$ and $V$.

# Real K-space pairs with a common endoscopic target

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), I.1.8, p. 12 and I.1.11, pp. 16–17, use the same endoscopic
space for all components. The set of corresponding pairs for the K-space
is the disjoint union of the sets of pairs for the individual components.

Fix a real `KSpace` and a reference component $i$. Take a geometric norm
chart $N$ there, with target the base change of a real group $H$ equipped
with a geometric twist. Write $S$ for the endoscopic space on the
contracted product. `KSpace.SpaceMatches` tests a fixed point $\delta$ of
$S$ against a real point $p$ of the K-space. It transports $p$ to the
geometric component $i$ by the frame and checks membership in the
[geometric image](SpaceNorm.md) of $\delta$. `KSpace.SpacePairs` adds
strong regularity of $p$ in its own component. These definitions also
apply when $S$ has no fixed points, in which case the pair set is empty.

`KSpacePairsStatement` assumes finite geometric outer order on $i$,
Weyl compatibility of $N$, restriction of its torus map to a specified
map of geometric centers and the induced actions on $S$ for that map.
It identifies the summand at $i$ with [the set $D$](RationalDiagram.md).
For each fixed $\delta$, the matching predicate is invariant under
`KSpace.Stable`. If $p$ matches, the matching points are precisely those
geometrically conjugate to $p$ across the components.

For every fixed origin $x$ of $S$, the statement supplies the restricted
real actions, the algebraic twist at $x$ and [norm data](PointNorm.md)
in its chart. Writing $\delta=b x$ identifies matching with the test
`KSpace.NormMatches`. Transport of this single norm chart gives norm
data $M_j$ on every component. The asserted equivalence from the sum
of [the pointed sets of pairs](KNorm.md) sends $(j,(b,p))$ to
$(b x,(j,p))$. In particular each pointed target is semisimple when it
matches, as required in `ChartPairs`. The assertion compares charts
for one given endoscopic space and retains the source component label.

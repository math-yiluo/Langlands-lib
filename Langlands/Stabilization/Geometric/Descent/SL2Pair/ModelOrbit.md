# The shear on the global quarter-turn centralizer

Consider the rational lift $c=(t,1)$ in the invariant and endoscopic
descent sums of J. Arthur, *A stable trace formula II. Global descent
formulas*, §1, (1.8), and §2, (2.8). Take $t$ to be the quarter turn,
use trivial central data and let $S$ contain the archimedean place of
$\mathbb Q$ and the place over $2$. This calculation concerns the
contribution of $c$. The outer sum over matching rational lifts is
left intact.

Use the [global model](ModelGlobal.md) $H$ of the centralizer, assuming
`CentralizerStatement`, `Hilbert90Statement` and `RestrictedProductStatement`.
The isomorphism from the model to the unique component of $H$ is the
identity. Consequently `modelEmbedding_eq` identifies the global arrow
with `modelι`, and `modelEmbedding_represents` applies the representation
of the connected descendant for the identity quotient.

`modelDescendant` uses this arrow at the tuple of localizations of $c$.
Applying localization and the rational points functor to the arrow equality
proves `modelDescendant_map`. In particular these are the same local maps
used to pull back the split levels in `modelLevel`. Localization commutes
with evaluating the arrow on the rational shear. Its image is $u=(1,n)$,
where $n$ is the upper transvection. Multiplication in the two matrix
coordinates then proves `modelDescendant_jordan`, the equality of the
product with the localization of $(t,n)$.

Assume also `JordanStatement`. The inclusion of the essential places in
$S$ supplies the archimedean condition for the [shear orbit](ShearOrbit.md).
`modelOrbit_x` computes its rational point as `modelShear`.
For a distribution basis $D$ on $H$, `modelIndex` is the orbital label of
this class. The admissibility and elliptic unipotent membership results
for the shear give `modelIndex_admissible` and `modelIndex_mem_ΓellUnip`.

For any `CoefficientFamilies` on $D$, suppose conjugation is compatible
with the unipotent basis in the indicated component. Applying
[`shearTerm_eq`](ShearDescent.md) to `aEndEll` and `aEll` proves
`modelTerm_aEndEll` and `modelTerm_aEll`. Each weighted inner sum is the
corresponding elliptic coefficient at `modelIndex`. This evaluation uses
neither an equality between these two coefficients nor the global descent
formula for their ambient counterparts.

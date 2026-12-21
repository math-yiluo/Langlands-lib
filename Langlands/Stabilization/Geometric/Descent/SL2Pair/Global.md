# The restricted product for the split pair

Let $G=\mathrm{SL}_2\times\mathrm{SL}_2$ over a number field $F$.
The global $K$-group construction of Arthur, *A stable trace formula I*,
§4, pp. 51–53, requires a product comparison on adelic points.
`RestrictedProductStatement` asks for the following equivalence for
every family $x_v\in G(F_v)$ in the coefficient-point realization.
\[
 (\exists y\in G(\mathbb A_F),\ \forall v,\ y_v=x_v)
 \quad\Longleftrightarrow\quad
 x_v\in G(\mathcal O_v)\text{ for all but finitely many finite }v .
\]
Here $G(\mathcal O_v)$ denotes the subgroup `splitLevels` defined
using the split integral model. The statement concerns existence.
Separation of adelic points by their projections is available from
`AdelicGroupPoints.ext_atPlace`.

## Comparison of the two local models

The descent levels use points of the group defined over $F$ with
coefficients in a completion $L$. A local component instead uses
rational points of the group defined over $L$. `coeffComparison`
passes through the base change of the original group and then applies
the isomorphism `changeIso` defined by the common matrix coordinates.

For a domain $R$ with fraction field $L$, `localModel` takes the split
group over $R$ and `changeIso` as the generic identification.
On any integral section the two generic identifications cancel in
`coeffComparison_integral`. Thus `coeffComparison_mem` identifies
the two images of the integral sections. At a finite place these
sections form a compact subgroup in the local component by compactness
of integral points. The image is open since the canonical integers
agree with the open valuation subring inside the completion.

## Assembly

At each place the point equivalence carries the adelic projection to
the component localization. Applying the restricted product statement
to the inverse images of the given local points and using the membership
comparison proves `localLevel_restricted` under that hypothesis.

`globalGroup` uses this result and `Hilbert90Statement` for the
one-component construction. The latter supplies the component condition
over $F$ and over every completion. The closure maps come from
`ClosureMap.ofAlgebra`. The finite compact open subgroups are the actual
integral sections of `localModel` mapped to the generic fibre.

# From derived cap operators to the pointed supports

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.7.2 (pp. 128–129), chooses a geometric point on the smaller support over a finite-field point of its open stratum. This finite-field hypothesis permits the quasi-lift of §7.5.3 that gives the abelian action in Proposition 7.7.4. In the proof of that proposition (p. 130), the generic point is taken on the intersection of the larger stratum with the strict local base at the chosen point.

This module studies a conditional variant of the cap argument of §§7.4 and 7.7. It uses generic points on **both** supports in the ambient base. It assumes product comparisons with lifts of the quotient generators at those points. On a positive-dimensional smaller support the generic point cannot be a finite-field point, so the cited quasi-lift argument does not supply these hypotheses. The strict local data and their comparison with the two ambient fibres are also explicit inputs.

Throughout, the morphism $c:H\otimes A\to A$ acts on the ambient complex. The pointed summand $C$ comes with a retraction from $A$.

## Geometric hypotheses

`HasPointedProductModels` uses the degree $-1$ ordinary cohomology of the **same** $H$ on all supports meeting the open. For each allowed choice of generic points and support parameters it asks for polarized residue quotients of dimensions $2(d-\delta_i)$ (with natural subtraction), product models realizing generators by lifts to the full fibre, and cap neighbourhoods. Given a splitting by supports and a perverse sum, it requires two further comparisons for strict inclusions.

* At the larger support the affine part has a weight comparison in the given stalk coordinates.
* A strict local chart compares the smaller and larger supports at the top row of the latter. The chart is required for actions for which generators on $A$ are represented by lifts under the quotient, the inclusion of $C$ is equivariant, and the row actions satisfy the block and lowering conditions.

`HasStrictTateChart` asks for a strictly henselian local ring with noetherian spectrum and a point on it. For every specialization from its closed fibre to the chosen fibre given by sections and transport of geometric germs, one must supply the polarized coordinates of `HasPolarizedTateChart`. The ring, coordinates, weight comparison and product models remain inputs.

## Construction

`HasStrictTateChart.localCaps` chooses a section specialization by `HasLocalTateCaps.of_strict` and applies the chart there. `HasPointedProductModels.ambient` assumes a finite type base over a finite or geometric field of characteristic different from $\ell$, split perverse degrees for $A$, and endomorphisms commuting with $c$. It obtains the ambient exterior actions and their equivariant local lifts from the product models. For each compatible action on the retract, `PointedCapTransport.of_germs` uses the common derived action, its representatives on germs, the weight comparison and the local caps to give transport of the diagonal blocks. This proves `HasAmbientPointedCaps` under the stated hypotheses, a step toward the comparison in Proposition 7.7.4.

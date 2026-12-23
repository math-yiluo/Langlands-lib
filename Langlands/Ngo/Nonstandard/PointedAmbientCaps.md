# Cap lifts for the pointed stable summand

This is a reduction in the stable case of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§7.6–7.8, especially the application of
product freeness at the beginning of §7.8.

`HasAmbientPointedCaps` asks for finite generator spaces of ranks
$2(d-\delta_i)$ and exterior actions on the ambient total stalks at
the generic points of supports meeting the chart. For these actions it
requires the [product comparison](CapProduct.md) and
[equivariant local representatives](EquivariantCaps.md). The remaining
geometric input is [specialization of the rows](PointedCapTransport.md)
for actions on the retract compatible with inclusion and projection.
The generator spaces and ambient actions are chosen before the support
summands in perverse cohomology.

`IsSupportSummand.exactSupportSum` applies the split length statement
to the inclusion of the selected piece into the ambient perverse degree.
Each simple retract has the designated support by the projector identity.
This includes the empty decomposition of a zero piece.

`HasAmbientPointedCaps.pointed` works with a separated finite type base
over a finite or geometric field of prime characteristic different from
$\ell$, and assumes split perverse degrees on the ambient complex. The
product action statement and the free character criterion for the
trivial character give a free induced action at each indicated stalk.
`HasEquivariantCaps.ambient` retains the cap representatives after this
use of commutation. The retract cap lift statement then supplies one
compatible action per stalk. The support labels are distinct by subtype
injectivity, so the exact support sums just constructed give all the
required local lifts. Compatibility of the two retract maps supplies
the hypothesis of the specialization input. This proves
[`HasPointedCaps`](PointedCapGeometry.md) under these assumptions.
It does not construct the product comparison or the specialization maps.

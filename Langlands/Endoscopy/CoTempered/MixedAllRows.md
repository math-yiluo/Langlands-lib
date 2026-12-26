# The mixed comparison at ordinary rows and split plane orders

`Langlands.Endoscopy.CoTempered.MixedAllRows` states `AllRowsStatement` in the
namespace `MixedAllRows`. It uses the representation universe `max g r` of the
mixed lift. Its universe parameters in order are
`u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n f₂ s₂`.

## Origin and scope

In Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6(c),
pp. 132–136, the comparison on the smaller group has to apply to the member
used in the Jacquet calculation. The two applications here specialize
`MixedAllBranch.AllBranchStatement` to the interfaces in `MixedComponentLiftFamily`
and `MixedPlaneComponentStep`. The distinction between the two applications
comes from the order of the choices in those interfaces.

For a pair `P` and a fixed duality `Jd`, `Source P Jd Q` requires an expansion
of the chain, an additive equivalence `move` from the labels of `P.y` to those
of `P.x`, and `MixedAllBranch.Inputs` for this expansion, duality and equivalence.
It also requires `Q U` for each comparison `U` having that component map and
whose dual images agree pointwise with those of `Jd` by heterogeneous equality.
No equality of signs is required for this implication. The expansion can be
any realization of the same case and chain.

`AllRowsStatement` assumes the uniform comparison statement and its four
premises in `MixedAllBranch.Lemmas`. It asserts `Applications` with the
following two fields.

## Ordinary rows

`Applications.ordinary` takes `OrdinaryRows` to
`MixedComponentLift.FamilyRealizations`. Both predicates use the same selected
occurrence, marked summand, expansion and compatibility conditions, including
the first product, agreement of the ordinary line and the mixed block up to
simultaneous conjugacy. Both require the refined model. With the smaller packet
facts and good type, the second product is required for a distinct or shorter
block. In that good type clause, `OrdinaryRows` asks for `Source` with the
duality `I.swap.dual` and the property that the family table for the given
action and summand exists. The conclusion supplies a comparison with both the
family table and `MixedBranch.Factors` at the marked expansion.

## Split plane

`Applications.plane` uses the identity on block labels, a plane model, the
selection, boundedness and projection statements, their system, `C.d = 2`,
`C.t = 2`, a selection result, the existence inputs and an order `O` over
`result.input`. The source uses the duality `Q.swap.dual` of the given diagrams
`Q` and requires the corresponding `ComponentExtension` to exist. `PlaneRows`
requires the refined model and the second product for every preparation of `O`.
These assumptions give a nonempty `MixedPlane.ComponentApplication` for the
same plane, selection input and Weil family. The comparison in an application
is fixed before the universal quantifier over preparations in `AtComponentOrder`.

The local comparison hypotheses, analytic models, product computations and
compatibility with the Jacquet tables remain inputs. This result supplies the
factor comparisons within the two applications. It does not assert the final
scalar equation.

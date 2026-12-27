# From one Jacquet product to both mixed induction orders

`Langlands.Endoscopy.CoTempered.MixedOrdersStatement` combines selection, negative induction and the ordinary parameter calculation for the smaller member in [AGIKMS, §7.6, pp. 132–137](https://arxiv.org/abs/2410.13504v3), case (4c) of Lemma 7.2.3. The distinction between an ordinary inner presentation and induction to the split orthogonal plane comes from the packet table formulation.

Fix the original case, the chain, scalar coordinates, the replacement pair and a Weil family. Assume the packet input at the original degree, the common segment formulas and the original ordinary data in that family. The general implications used are the unpacking and retained-parameter statements with their replacement, prefix, embedding, transposition, direct sum and Weil matching hypotheses, together with component selection and local independence.

`MixedOrders.Results` records two conclusions.

* `prepare` applies to a component selection input with the diagonal group equal to the swapped inducing group and the diagonal packet members tempered. It assumes the missing-block vanishing, commutation with the positive induction at length $t+2$, and `MixedOrders.Models`. The latter asks at each selected occurrence for a negative induction model and a Jacquet product using that model's induction family. There is a `MixedPlane.ComponentOrder` and the selection is unique. Uniqueness concerns the occurrence data and makes no assertion of uniqueness of induction models.
* `ordinary` applies to any ordinary comparison model with such a selection input. Given uniqueness of selection and a component order, it supplies the orders and products of `MixedComponentLift.FamilyOrders` in the fixed Weil family.

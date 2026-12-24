# Preparing the member at one component selection

The inducing step in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, §7.6, proof of Lemma 7.6.1, p. 134, motivates
this construction for the split plane. `MixedPlane.ComponentOrder` fixes
a selected occurrence in `MixedComponentSelect.FamilyInput`, an order of
negative segments and the `ComponentProduct` for that order. The selection
input asks for ordinary temperedness on the swap group and in degrees
above two. The construction keeps the occurrence fixed as the parameter
representative varies. No uniqueness argument for the selection is needed.

`ComponentOrder.prepare` assumes the embedding statement, the ingredients
of `MixedMember.Preparation`, case (c), the standard range and trace
catalog, a realization of the smaller induction, existence inputs for the
standard modules and Jacquet vanishing at absent blocks. The embedding
statement supplies vanishing at higher exponents of the right parity and
occurrence in the ordered product. Together with the first-exponent test
and the ordering data these give the packing for the smaller member.
The rank comparison identifies the GL trace. The original coordinates
supply the ordinary line, its dimension and the infinitesimal character,
and `catalog_of_coordinates` identifies the traces for the chosen Weil
family. The proof passes the line equality and the first product as the
extra predicate of `MixedMember.prepare`. Thus `ComponentOrder.Prepared`
retains both of them for the marked summand.

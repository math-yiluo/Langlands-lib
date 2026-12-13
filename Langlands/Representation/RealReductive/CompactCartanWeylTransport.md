# Weyl differences for the identity-component quotient

This module extends the calculation of `CompactCartanWeylDifference` to the
Weyl group used in `HasBlattnerSpectrum`. It is an internal transport argument
for the compact Weyl quotient, with the connected calculation in the setting
of Knapp (1986), printed p. 131. No connectedness assumption is imposed on
the ambient real reductive group.

The equivalence of Cartan forms for the identity component preserves the
compact positive roots, hence also their half sum. Transport the dominant
parameter, its shifted analytically integral differential, and its
nondegeneracy to the connected group. Apply the compact lowest weight
formula there and pull the inequalities back by preservation of the root
pairing. Integrality in the original group follows by adding twice the
full half sum to the shifted parameter, then subtracting twice the compact
half sum.

Every representative in the normalizer already lies in the identity
component. The defining pointwise adjoint conditions identify the two
compact Cartan subgroups under inclusion. Thus the representative normalizes
the subgroup there too, and if it centralizes it, it centralizes the original
subgroup. Transport of forms intertwines inverse adjoint pullback because
the two adjoint actions agree in the ambient algebra. Apply the connected
Weyl difference theorem, then map its list of roots back by the inverse
linear equivalence. An empty list upstairs forces the original class to be
the identity.

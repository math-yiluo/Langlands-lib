# Local apartments through points fixed by unramified torus units

`KPBuildingDatum.HasApartmentsForUnitFixedSplitTori` uses the unramified
model comparison of a supplied building datum. Given a split subtorus
whose unramified units fix the image of a local building point, it asks
for a translated local chart through that point and a factorization of
the subtorus through the chart's maximal split torus.

`KPBuildingDatum.exists_apartment_of_unitFixed_splitTorus` derives the
property from the Bruhat–Tits model axioms. The unramified model comparison
for the singleton gives a closed split lift of the subtorus to the neutral
model. A local chart through the point supplies a reference integral
torus with maximal split special fibre.

The auxiliary lemma `IntegralModel.exists_integralPoint_subtorus_factor`
extends the residue subtorus to a maximal split torus in the connected
smooth special fibre and conjugates that extension into the reference
torus. It lifts the resulting closed homomorphism of split tori and its
transporter over the Henselian integer ring. The generic point of the
transporter fixes the local building point by the integral-point clause
of the model axioms. It translates the reference chart to the desired one,
and its generic conjugacy equation gives the factorization.

This is the apartment containment step of the toral descent lemma in
Prasad–Yu, *On finite group actions on reductive groups and buildings*,
§1.9.3, printed p. 556. The integral model inputs are Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Axiom 4.1.20, in particular
part (3) on the reference split torus (printed p. 163), and Axiom 4.1.27
(UR 4 on printed pp. 165–166).

# Weyl orbit numerators for a fixed discrete-series character

`HasRegularOrbitNumerators` describes local exponential expansions of a
function on a real reductive group with prescribed central character. Choose
any Cartan subalgebra and a parameter $\nu$ representing the character there,
with $w\mapsto w\nu$ injective on the complex Weyl group. At each regular
point fixing the Cartan pointwise, the numerator in translated exponential
coordinates is a sum with exponents $w\nu$. The assertion permits every
real regular sorting element and compatible sorted basis, and any weight
basis for computing the half sum of positive roots.

The first implication uses `CartanSliceTraceExpansion`. Given regular
central eigenfunction germs, transport of the parameter character to the
exponential chart cancels its original transport from that chart. The
highest-weight character identity gives the Verma central character with
parameter $\nu-\rho$. A small ball around zero stays regular after
translation, and is open and preconnected. The expansion on this ball gives
a numerator germ. Inversion in the Weyl group changes the indexing from
$w^{-1}\nu$ to $w\nu$.

`hasRegularOrbitNumerators_of_discreteSeriesFormula` supplies the germs
for a full-slice character of an irreducible unitary representation of a
connected group, given the discrete-series formula at a regular compact
parameter with the specified positive system. As in
`DiscreteSeriesParameterCentralCharacter`, the action of the center on
the Harish-Chandra module is scalar. Evaluate it at a compact regular point
where the character is nonzero and compare with the radial derivative of
the compact formula. Cancellation identifies the scalar with the prescribed
central character. At every regular point a compact smooth test agrees
locally with the character and is locally invariant under conjugation. Its
right central derivatives give exactly the eigenfunction germs used above.
This provides the regular expansion input for the real-wall argument in
Knapp, *Representation Theory of Semisimple Groups* (1986), printed
pp. 434–436, without asserting a sign for any exponent.

# Twisted orbit functions on finite products

`HasIntegrableOrbitalMeasure.pi` combines orbital measures for factors
with continuous twists into one for the coordinatewise twist on the finite
product. This extends the integrability argument of `PiOrbitalProductFormula`
to the twisted orbits needed for the similitude products in Kottwitz (1986),
§4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285.

The twisted centralizer is characterized by the centralizer conditions
in each coordinate. It follows from `exists_compatible_piLeftQuotient` in
`PiQuotientMeasure` that one can choose two-sided Haar and quotient measures
so that the map taking the class of a tuple to the tuple of classes
preserves measure. Regularity of the factor quotient measures and the
countability and local compactness hypotheses give σ-finiteness.

`chartOrbitLinear` is the linear map sending a test function to its twisted
orbit function on the left quotient. On a pure tensor this map gives the
pullback of a product of integrable orbit functions. Integrability follows
by the finite product theorem and preservation of measure. Induction on
the span of pure tensors gives the claim for every Schwartz–Bruhat test.

# Transfer of central annihilating polynomials across covered Levi refinements

`aeval_eq_zero_of_kpLeviJacquet` transfers a polynomial identity from an actual
normalized Jacquet module inside a covered Levi to the source smooth
representation. It assumes that the Jacquet functor detects the irreducible
subquotients of this representation and that the tested element is central in
the larger Levi. `hasStrictAnnihilator_of_kpLeviJacquet` is the same transfer
for the predicate `HasStrictAnnihilator` of `KPStrictJacquetPolynomials`.

The proof uses the canonical quotient to the split radical's coinvariants.
The tested element commutes with the radical, so its conjugation has Haar
modulus one. The quotient map therefore intertwines the tested source action
with the normalized Jacquet action. Exactness and the detection hypothesis
then give the transfer of the annihilating polynomial. This is applicable
when the source is an intermediate Jacquet module and the known polynomial
identity is on a finer one. Normalization of the covered parabolic functors
follows Kaplan–Lapid–Zou, §5.1.

## Source

Kaplan, Lapid, and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, §5.1, printed p. 1067. DOI `10.1090/ert/659`.

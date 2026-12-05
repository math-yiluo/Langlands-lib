# Singleton contour shift over whole planes

`intervalCentreWallIntegrand` writes the wall of fixed real coordinate in the
Euclidean imaginary-centre space. `integral_singletonPlaneShift` compares
integrals on two such walls across a strip containing the listed singleton
poles, all joining intervals of equal block rank.

The proof uses the unit-line coordinates and Fubini to express the two wall
integrals as integrals of one-variable vertical line integrals. For almost
every transverse vector it uses the one-variable residue formula under the
assumed holomorphy of the cleared numerator and the vanishing limits of the
horizontal integrals. Distinct poles carry the simple residue coefficient
obtained by omitting the crossed factor and dividing by its slope. The
measure-preserving projection converts the transverse integral of each
coefficient to the integral on its whole imaginary crossing plane with
Euclidean density `√(m t * m h / (m t + m h))`. Integrability of the plane
coefficients gives integrability of the pulled-back residue terms.

This realizes the contour step in C. Mœglin and J.-L. Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), §III.6, p. 660, formula (3), for the Euclidean measures
and the supplied integrability and slice hypotheses.

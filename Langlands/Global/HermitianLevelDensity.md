# Construction of the Hermitian level density

`frameLevelDensity` is the character series of the functional obtained by integrating a continuous function of the level class against an integrable weight on the adelic triples. The level map is continuous by continuity of the Hermitian form, multiplication and regular trace, followed by assembly into rows and passage to the quotient. In particular it is measurable for the Borel structures.

Suppose all nonzero symmetric rational elements are units and the phase integrals are summable. `levelFunctional_frequency` identifies each nonzero character moment with an inverse phase integral using the trace coordinates. The zero moment is the integral of the weight. The resulting complex family is absolutely summable. The supremum norm of the continuous density is bounded by the absolute value of the zero moment plus the sum of the absolute values of the phase integrals.

`isFrameLevelDensity_of_summable` uses the separation and orthogonality of the quotient characters in `integral_characterDensity`. The resulting function represents the weighted image under the level class map. `frameLevelDensity_origin` then applies the Fourier identity of `HermitianLevelSeries` to compute its value at the origin.

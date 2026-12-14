# The phase series as a value of a compact quotient density

`frameLevelClass` maps an adelic triple to the class of its Hermitian value in trace coordinates modulo the rational rows. `IsFrameLevelDensity` says a continuous complex function on this compact quotient represents integration of the test against every continuous function of the level class, with the normalized quotient Haar measure.

The constant Fourier coefficient of the density is the integral of the test. For a symmetric rational unit, `frameLevelRow_character` identifies the corresponding quotient character pulled back to triples with `adelicFramePhase`. Its conjugate therefore gives the inverse phase in the Fourier coefficient.

When every nonzero symmetric element is invertible, `nonzeroFrequencyEquiv` reindexes all nonzero coefficients by symmetric units. Under summability of the phase integrals, adjoining the zero coefficient gives `hasSum_levelCoeff`. The complex series then converges absolutely, so Fourier inversion on the compact quotient at the origin yields `phaseIntegralSeries_eq_levelDensity`. This criterion assumes existence of the continuous density and summability.

# Regular nonelliptic real orbital vanishing

`RegularRealOrbitalVanishingStatement D C` passes regular nonelliptic stable
vanishing to the individual real orbital integral with any compatible
quotient measure for a right-invariant centralizer Haar measure. This extends
the single-class vanishing in `HarrisNonEllipticSingleClass` from the
trace-density normalization to the normalizations of the geometric side.

The proof chooses a trace-density normalized orbital measure for the regular
semisimple point. Its orbital integral vanishes by
`orbitalIntegral_eq_zero_of_isRegularSemisimple`. The two right-invariant
centralizer Haar measures differ by a positive scalar. The compatibility
formula rescales their quotient measures by the inverse scalar, which
preserves vanishing of the orbital integral.

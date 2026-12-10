# Twisted orbital measures on a regular triple fibre

For regular triples with a fixed rational stable class and ordinary away class, `regularTripleNormOrbitals` uses the twisted entries of the triples as representatives of the norm classes at \(p\). It extends the centralizer Haar and quotient measures of the triples to a compatible family on the norm locus.

The geometric conjugator in `RegularTripleOrbitalData.atPEquiv_spec` identifies a twisted norm with its triple's rational entry at \(p\). Composing it with geometric conjugacy of rational entries gives the required norm condition for the fixed class. The bijection `regularTripleFibreEquivalence` identifies each twisted entry with one of the original norm representatives up to twisted conjugacy. Transitivity and symmetry transfer the covering and distinctness conditions to the triple entries. Then `orbitalMeasuresAtRepresentatives` extends the prescribed measures.

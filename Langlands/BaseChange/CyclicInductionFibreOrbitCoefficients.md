# Equal coefficients on an induced Euler fibre

`CyclicInductionFibreOrbitCoefficientsStatement` considers a family of
distinct cuspidal classes with the same induced Euler polynomials as a
reference class at almost all base places. Induced Euler recovery puts
each member in the Galois orbit of the reference. The orbit is finite.
If the total coefficient is nonzero and the traces agree on this orbit
for the tests in question, the trace sum may be written using the entire
orbit with one nonzero coefficient. Choose a cuspidal realization and an
irreducible admissible presentation for each distinct orbit class. The
common coefficient is the original total coefficient divided by the
cardinality of the orbit.

`nonempty_presentationComponentVia_equiv_of_inversePower` identifies the
component of an inverse global conjugate in the prescribed local model.
The tensor comparison carries each power of the global generator to the
same power of the local generator. Read the arithmetic transport
equivalence through this comparison. The resulting equivalence gives
`cyclicInductionFibreGaloisCharacter`: the two characters agree on an
invariant upper test by Haar invariance, and they agree on the upper
member of a regular matching pair by local Galois trace invariance.

These are the spectral fibre and local invariance steps of Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*,
Duke Math. J. 78 (1995), §§8.2–8.10. The coefficient argument uses the
finite orbit of distinct classes, so it allows a reference with a
nontrivial Galois stabilizer.

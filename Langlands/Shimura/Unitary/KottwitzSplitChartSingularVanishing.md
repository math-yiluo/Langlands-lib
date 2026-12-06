# Orbital vanishing at semisimple non-norms of split charts

The theorem `splitChartSingularOrbitalVanishing` proves
`SplitChartSingularOrbitalVanishingStatement`. For a semisimple point
\(\gamma\) with empty norm fibre, the orbital integral of \(f_j\) vanishes
at every point \(x\) stably conjugate to \(\gamma\), for the compatible
quotient measures in the statement.

The split coordinates identify the base group with a product of general
linear groups at the upper places and a \(\mathrm{GL}_1\) multiplier
group. Geometric conjugacy to \(\gamma\) diagonalizes the matrix of \(x\)
at each upper place after scalar extension. The radical of the matrix
characteristic polynomial is squarefree, and a power of it is divisible
by the characteristic polynomial. Its evaluation is therefore nilpotent.
After scalar extension and conjugation the evaluation is a diagonal
nilpotent matrix, so it is zero. Injectivity gives a squarefree
annihilating polynomial for left multiplication by the original matrix.

If every coordinate of \(x\) were a norm, the split norm construction
`exists_isNormOf_of_isNorm_baseCoordinates` would give a norm lift of
\(\gamma\). At an upper place whose coordinate is a non-norm, the
unramified general linear concordance supplies vanishing at regular
semisimple non-norms. The invariant clopen neighbourhood and regular
orbital density argument in `SemisimpleOrbitalVanishing` extend this
vanishing to the coordinate of \(x\). If the multiplier is a non-norm,
the rank-one unramified base change fundamental lemma applies directly
because every \(\mathrm{GL}_1\) element is regular semisimple. These are the
factor and multiplier results used in `KottwitzSplitChartRegularIdentity`.

The base change function is a product of the spherical functions in
these coordinates. Choose right invariant centralizer Haar measures and
compatible quotients for the factors. The finite product quotient and
`twistedOrbitalProduct` for the identity twist express the orbital
integral as the product of the factor integrals. One factor vanishes.
The product of the spherical Haar measures transports to the ambient
Haar measure giving the chart level volume one. Proportionality of
right invariant Haar measures on the centralizer of \(x\), together
with `IsCompatible.smul_eq_smul`, expresses the requested quotient
measure as a scalar multiple of the transported product quotient.
Integration against that multiple preserves the zero value.

The vanishing is the non-norm conclusion of Arthur and Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter I, Lemma 3.6, printed p. 26, applied here through
the split coordinates. The proof retains the regular stable matching
hypothesis of the statement and obtains the regular vanishing needed
for density from the general linear concordance and the rank-one
fundamental lemma.

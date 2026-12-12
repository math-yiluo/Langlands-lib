# The compact Cartan character of a limit of discrete series in split rank at most one

This proves `LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement` for
the identity component of the zero group. The proof uses the fixed-data
lemma `RealReductiveGroup.IsLimitOfDiscreteSeries.compactCartanCharacter` on
that connected group. The lemma uses the compact Cartan and tensoring data
of the limit, so its argument is independent of the split rank of the
original group.

The limit supplies a discrete series of parameter \(\lambda+\mu\) and a
finite-dimensional representation of lowest weight \(-\mu\). The regularity
of \(\lambda+\mu\) and dominance of both summands identify the positive
system of the discrete-series formula with \(\Delta\). Haar rescaling lets
the discrete-series character and the limit character be evaluated for the
same measure on the zero group, which here is the full group.

At a regular compact Cartan element, the product of the discrete-series
character and the finite-dimensional trace expands into geometric
exponentials. In the summand indexed by a Weyl element \(w\) and a trace
weight \(\omega_i\), the exponent is
\(w(\lambda+\mu+\omega_i)-\rho_\Delta\). The radial evaluation of the
central projector multiplies this term by its central character value at
the projector. Weyl invariance removes \(w\) from the central character.
The quadratic Casimir comparison for the imaginary dominant parameter
\(\lambda\) shows that the target central character occurs only at the
lowest weight. Thus each Weyl summand retains the coefficient of the
lowest-weight line at the inverse conjugate of the Cartan element.

Multiplication by this Weyl-translated lowest-weight character shifts the
differential in the numerator from \(w(\lambda+\mu)-\rho_\Delta\) to
\(w\lambda-\rho_\Delta\). The determinant signs and opposite-root
characters come from the discrete-series formula. The character of the
tensoring image is the result of the right central differentiation, giving
the stated formula even when the image is zero.

`isCompactCartanCharacterFormula_of_tensorGerms` performs the radial
calculation from a local tensor character representative at each regular
point and the values of the central projector on the shifted weights.
`IsLimitOfDiscreteSeries.compactCartanCharacter` obtains these
representatives by comparing the trace pairings of the regular characters.

This implements the tensoring step in Knapp, *Representation Theory of
Semisimple Groups* (1986), Proposition 10.44 (b), printed pp. 379–381, and
the proof of Theorem 12.26 (a), printed pp. 460–466.

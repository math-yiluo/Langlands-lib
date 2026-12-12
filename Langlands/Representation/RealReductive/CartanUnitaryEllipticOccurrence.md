# Unitary elliptic Cartan occurrence from local parameter existence

`RealReductiveGroup.hasUnitaryEllipticOccurrence_of_existence` constructs an
elliptic occurrence witness from character regularity and the existence of
representations for regular and nondegenerate singular parameters on
\(({}^0G)^\circ\). It takes the differential of the genuine cover character
and uses `exists_ellipticCartanDiscreteSeries_of_regularDifferential` in the
regular case.

In the singular case, absence of a negative stabilizer supplies a dominant
nondegenerate parameter on \(({}^0G)^\circ\). The prescribed limit hypothesis
gives an irreducible unitary representation there. Its norm-one subgroup
is the full group, so restriction to that subgroup preserves irreducibility.
The regular character theorem gives a character function with the induced
Haar normalization. The compact Cartan formula
`limitOfDiscreteSeriesCompactCartanCharacter` then identifies the character
numerator on the cover. The conjugation theorem
`exists_identityComponentCartanLimit_conjNormal` supplies limit data for each
conjugate of the representation. `exists_induced_ellipticCartanLimit` gives the
nonzero coefficient, and its constituent is unitary on \({}^0G\) in the
Hilbert norm of the witness.

`UnitaryEllipticOccurrenceOnLevisReductionStatement` expresses the resulting
implication for full Levis. The proof applies
`fullSliceRegularParameterExistence_of_discreteSeriesParametrization` on each
Levi's connected norm-one slice and uses the occurrence construction there.
This supplies the premise `HasUnitaryEllipticOccurrenceOnLevis` of
`cartanFourierCoefficient_of_ellipticCharacterData`.

The parameter and character arguments use the limit of discrete series
construction in Knapp, *Representation Theory of Semisimple Groups* (1986),
Theorem 12.26 and Corollary 12.27, printed pp. 460–466. The use of a nonzero
Cartan numerator coefficient in the Fourier formula follows Shelstad,
*Characters and inner forms of a quasi-split group over \(\mathbb R\)* (1979),
Lemma 5.3, printed pp. 40–41.

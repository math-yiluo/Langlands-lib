# Tempered decomposition of basic induction at an imaginary exponent

`basicImaginaryTempered` proves the decomposition for groups with connected
real points when the real part of the exponent vanishes on the specified
orthogonal complement of the split centre. Both Borel structures in the
statement are arbitrary.

For nondegenerate limits on connected groups the Harish-Chandra module is
simple. The coefficient estimate for irreducible limits and the induction
criterion for bifinite coefficients then give irreducible tempered unitary
realizations. The two limit reductions transport temperedness to the given
unitary limits used in the basic data.

`basicImaginaryTemperedReduction` separates the positive central twist,
which is trivial on the norm-one group. It uses `inductionBasicStatement`
for the unitary induction and `temperedInductionDecomposition` to split it
into finitely many irreducible tempered summands. Restoring the twist gives
the character and trace identities in the statement.

See Clozel and Delorme, *Le théorème de Paley–Wiener invariant pour les
groupes de Lie réductifs. II* (1990), printed pp. 194, 198–199 and 201,
including equation (2.1) and §2.2, Remark 3. For limits see Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 12.26 and
Corollary 12.27, printed pp. 460–467.

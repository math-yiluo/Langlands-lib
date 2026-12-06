# Matched cusp forms with nonzero twisted trace for a σ-stable supercuspidal

`Langlands.BaseChange.twistedSupercuspidalCuspFormMatching` proves
`TwistedSupercuspidalCuspFormMatchingStatement.{u, v, uW}` at its three free universe parameters.
Let `F` be a characteristic-zero nonarchimedean local field and `E` a cyclic field extension
with its module topology and a generator `σ`. For `0 < n`, an irreducible supercuspidal
representation `τ` of `GL_n(E)` with σ-intertwiner `A`, and Haar measures on `GL_n(F)` and
`GL_n(E)`, the theorem gives concordant Schwartz–Bruhat test functions with vanishing
constant terms and nonzero twisted trace against `τ` and `A`.

## Proof

The proof takes the universe of the descended representation of `GL_n(F)` to be `uW`.
It combines the following Library results.

1. `sigmaStableSupercuspidalDescentReduction` applies `cuspidalSigmaLiftExistence` at orbit
   length one to descend a σ-stable irreducible supercuspidal with its prescribed intertwiner.
   The existence theorem formalizes the converse in Henniart–Lemaire II.4.12, Remarque.
   ([SigmaStableSupercuspidalDescentReduction](SigmaStableSupercuspidalDescentReduction.md),
   [CuspidalSigmaLiftExistenceProof](CuspidalSigmaLiftExistenceProof.md)).
2. `supercuspidalCoefficientEllipticMatching` takes the inverse character identity at
   associated regular elliptic pairs. It constructs cusp forms by cutting off matrix
   coefficients with a determinant window. Their orbital integrals match at those pairs,
   the ordinary form vanishes pointwise at regular elliptic non-norms, and the twisted
   trace is nonzero.
   ([SupercuspidalCoefficientEllipticMatching](SupercuspidalCoefficientEllipticMatching.md)).
3. `twistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatching` applies descent
   with generator `σ⁻¹` and intertwiner `A⁻¹`. The forward implication of II.2.9 gives
   the inverse character identity required by the elliptic matching theorem. At associated
   regular pairs off the elliptic locus, the two orbital integrals vanish by
   `cuspFormOrbitalVanishing` and `cuspFormSigmaOrbitalVanishing` (II.4.5). At regular
   semisimple non-norms, the ordinary orbital integral vanishes by ordinary cusp-form
   vanishing on the nonelliptic locus and by pointwise vanishing on the elliptic locus.
   This gives concordance (I.2.5).
   ([TwistedSupercuspidalCuspFormMatchingReduction](TwistedSupercuspidalCuspFormMatchingReduction.md)).

## Sources and scope

- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011). I.2.5, printed pp. 17–18. II.2.9,
  printed pp. 69–70. II.4.5 (1), printed pp. 86–88. II.4.6 (2), printed p. 88.
  II.4.12, Remarque, printed p. 97. The PDF page numbers are eight larger.
- The auxiliary-place conditions in Henniart–Lemaire II.6.3–II.6.4, printed pp. 119–121,
  motivate the construction. The ordinary auxiliary factor vanishes outside the regular
  elliptic locus and is a linear combination of coefficients of smooth irreducible cuspidal
  representations. The twisted auxiliary factor vanishes outside the σ-regular σ-elliptic
  locus and uses coefficients of smooth irreducible σ-stable cuspidal representations.
  The comparison in II.6.6, printed pp. 122–123, applies to concordant products satisfying
  all conditions of II.6.3–II.6.4 with its associated centralizer Haar normalizations.

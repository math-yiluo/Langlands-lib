# Proof of Levi Weyl preservation of complementary positive roots

`Langlands.GroupScheme.leviWeylPositiveRootComplement` proves
[`LeviWeylPositiveRootComplementStatement`](LeviWeylPositiveRootComplementStatement.md),
the second root fact used in Renard's proof of V.4.6(i), printed p. 121
and PDF p. 127 of the 9 July 2026 edition. Renard argues with the
indivisible relative roots. The proof below treats the chosen ambient
set \(R\) uniformly, so it covers both the full and the indivisible
relative roots.

Fix a generic cocharacter \(\nu\) and a set \(J\) of simple roots.
`relativeRootSystem` supplies the relative root system of the maximal
split torus. `standardCocharacter` gives a standard cocharacter
\(\zeta\) for \(J\). `StandardRootTriple.standard_sets_pairing`
identifies `standardLeviRootSubset R J` with the roots of \(R\) that
pair to zero with \(\zeta\). By
`IsStandardCocharacter.pairing_nonneg_of_positive`, every
\(\nu\)-positive relative root pairs nonnegatively with \(\zeta\). So a
positive root \(\alpha\) of \(R\) outside the Levi subsystem satisfies
\(\langle \alpha, \zeta\rangle > 0\).

Let \(w\) lie in `standardRelativeWeylGroup i ν J`. By
`mem_standardRelativeWeylGroup_iff`, \(w\) is the class of a rational
normalizer point \(n\) of the torus lying in `standardLevi i ν J`.
The second part of `standardCocharacter` identifies this Levi with the
dynamic centralizer of \(\zeta\).
`latticePairing_weylAction_of_mem_dynamicCentralizer` then gives
\(\langle n\cdot\alpha, \zeta\rangle = \langle \alpha, \zeta\rangle > 0\).

`IsRelativeRootAmbient.mapsTo_relativeWeylCharacterAction` keeps
\(n\cdot\alpha\) in \(R\). Its strictly positive \(\zeta\)-pairing
makes it \(\nu\)-positive by `StandardRootTriple.positive_of_pairing_pos`.
The same pairing is nonzero, so \(n\cdot\alpha\) is outside the Levi
subsystem by the description from `standard_sets_pairing`.

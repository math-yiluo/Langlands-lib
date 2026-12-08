# The Moy–Prasad Lie coset criterion from rational Hilbert–Mumford

`lieCosetUnstableIffDegenerate` proves `LieCosetUnstableIffDegenerateStatement`,
the equivalence in Kaletha–Prasad, Proposition 13.7.4(2), under the supplied
local-field, apartment, integral-model and reductive-quotient hypotheses.
It applies at every real depth. The implication from degeneracy to geometric
instability is `degenerateLieCosetIsUnstable`.

For the converse, shift the depth from \(r\) to \(r+n\) with
\(n=\lceil-r\rceil_+\). Geometric instability of the shifted grade gives a
cocharacter of the reductive quotient over the finite residue field by
`finiteFieldRationalHilbertMumford`. Its orbit on the grade has only strictly
positive Laurent exponents. The proof lifts the cocharacter through the
unipotent radical and then to the depth-zero integral model by Henselian
lifting. The equality specifying the descended action identifies the orbit
under its reduction with the quotient orbit.

The Laurent coefficient formula shows that the nonpositive integral
weights have zero image in the grade. The sum of the positive integral
weights thus represents the same class by `moyPrasadGradedLieCoordinates`.
Its generic Lie image lies in the positive adjoint weight spaces of the
generic cocharacter. Scaling by \(\pi^{-n}\) preserves those weight spaces,
and `mem_plusReal_of_pow_smul_mem` puts the difference from the original
representative in \(\mathfrak g_{x,r+}\). The rescaled image is a nilpotent
element of the original coset in the sense of Definition 13.6.5.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  Proposition 13.7.4(2), printed pp. 483–484, PDF pp. 514–515.
  Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`.
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- George R. Kempf, *Instability in invariant theory* (1978), Corollary 4.3,
  p. 313, for the rational contraction over a perfect field.
  Literature ID `provided-f862cbc8e14114127d20c224d2a0fd63327d28ebf70219515e9e063a2eb89040`.
  SHA-256 `5ae56567fe17861e6d91c4dc50a586f970ff46d197ab2f6e131acd100836c61f`.

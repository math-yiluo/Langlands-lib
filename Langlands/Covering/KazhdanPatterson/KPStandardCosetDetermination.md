# Determination by standard tests on a tame KP cover

`equiv_of_kpCoverStandardParameter` concerns two irreducible admissible
representations of a rank $r+1$ KP cover with the same genuine coefficient
character, each with a line fixed by the normalized integral splitting.
Assume the tame Hilbert pairing and diagonal law, and assume $n$ is prime
to $(r+1)(1+2c)-1$. Use a uniformizer satisfying `HasKPStandardGenerators`,
as supplied in characteristic zero by `exists_kpStandardGenerators`.
Equality of the parameters read from the standard power tests implies
equivalence. The same auxiliary p-adic field is used to encode both lists
of standard scalars.

## Recovering the central character

Schur's lemma supplies both central characters. Their restrictions to the
coefficient subgroup agree by genuineness. The last standard test is the
compact double coset of the scalar uniformizer power. Thus equality on that
test gives equality of `kpCentralUniformizerValue`. Pulling back along the
scalar power lifts gives two characters of the linear scalars. Each kills
integral units by the fixed vector property. Writing a field unit as a power
of the uniformizer times an integral unit gives equality of these pullbacks.
`kpCentralCharacter_ext` concludes by the description of the centre under
the coprimality hypothesis.

## From the finite list to all power diagonals

`kpPowerCosetValue_eq_of_standard` applies `IsSphericalCellTransfer.corner_eq`
to the spherical transfer for this common central character. Every standard
tuple is dominant because the absolute value of the uniformizer is at most
one. The normalizing ratios of half moduli are nonzero and cancel when
comparing compact tests. The extra linear generator, the inverse scalar
uniformizer, transfers to a power diagonal whose scalar is already determined
by the central character. Hence all power-diagonal scalars agree.
`equiv_of_kpPowerCosetValue` finishes the proof.

# Rank-one spectral presentations at all unramified places

`Langlands.Automorphic.RankOneHecke.unramifiedPresentation χ` is a spectral presentation of
the rank-one cuspidal realization `RankOneHecke.cuspidal χ`. Its exceptional places are
exactly the finite places where the Hecke character `χ` is ramified. At each remaining
place its Satake spectrum consists of the single uniformizer value of `χ`.

The construction starts with the determinant twist of the constant presentation. It keeps
its slice, factors and reference vectors. The new starting set of the restricted tensor
product is the finite ramification set of `χ`. Outside that set the local determinant
character is trivial on integral matrices, so the same nonzero reference vectors are fixed.
The restricted tensor equivalence and intertwiner for the identity maps of the factors
identify the two tensor realizations. Each new embedded local component is equivalent to
the old component through the common factor. The standard Hecke operators of the
unramified determinant twist scale by powers of the uniformizer value, and their scalar
equations pass across this equivalence.

`rankOne_isUnramifiedAt_of_hasCentralCharacter` reads the central character at a
nonexceptional place of a supplied lower presentation. An integral unit acts by its
central-character value on a nonzero spherical vector and also fixes that vector. The
result detects unramifiedness of the character. The uniformizer value is the top Satake
coefficient by `finiteUniformizerValue_eq_elementaryCoefficient`. In rank one it is the
sole Satake parameter.

For a number field extension \(E/F\), the norm pullback of `χ` is unramified above
every place where `χ` is unramified. At a place of ramification index one its
uniformizer value is the residue-degree power of the lower value, by
`HeckeCharacter.normComp_finiteUniformizerValue`. Applying these facts to the new
presentation proves `unramifiedPresentation_normComp_satake` at every allowed place.
Cofinite unramifiedness of the extension then gives
`unramifiedPresentation_normComp_isArithmeticWeakBaseChangeOf`.

`RankOneHecke.rankOne_eigenvalues_eq` identifies the singleton spectrum with the value of the central character at a uniformizer.

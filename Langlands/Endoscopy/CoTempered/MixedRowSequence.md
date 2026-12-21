# The pinned sequence on the prescribed Arthur rows

`RowModels` records two ordinary identifications and temperedness of the
diagonal row. The diagonal row is identified with the kernel of an
`Original` sequence and the standard module presenting the source row
with the middle representation. For the application in AGIKMS, Proposition
4.5.2, these identifications concern the representations before duality.

The middle representation surjects onto the irreducible right end. The
strong head property in `ArthurNormalized.standard` therefore identifies
this end with the source row. `RowModels.extension` changes the models of
the original nonsplit sequence by these three equivalences. The action
on the standard module is that in the source normalization. The two
compatibilities of `MixedWhittakerRows` give `RowModels.sequence` on
pinned complexes. Both end complexes are literally `sourceComplex` of
the stated rows.

`RowModels.single` and `RowModels.family` apply the signed comparison of
`MixedPairSigned`. They transport standardness and the ordinary terminal
comparisons across the two given equivalences. In the family case, the
inclusion agrees with the map induced by the specified isolated embedding
after identifying its source. These results assume the terminal sign on
the diagonal row and the terminal comparison with scalar $β$ on the source
row, as well as the indicated ordinary comparisons. They do not deduce
those signs from the identifications of representations.

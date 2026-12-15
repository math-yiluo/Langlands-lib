# Grouping a central trace word by place

A letter consists of a place, a test index, and an adjoint flag. The function `kpWordAt` extracts the subword at one place, preserving order. `kpWordLetter` evaluates an individual scalar or its conjugate, in the convention of `KPSphericalCuspidalFamily.heckeLetters`.

`kpCornerWord_prod` groups a complex scalar product by any finite set containing all the places occurring in the word. Induction on the word reduces the assertion to multiplying by a single extra factor at the place of the first letter. An empty subword contributes one.

`HasKPSectorWeights.wordMoment` allows the place labels to embed into the full set of coordinates. It assumes sector weights for both tests and a convergent sum for the changed test. Outside the selected coordinates the factors agree. Inside, the changed factors must satisfy `IsKPSupportedReplacement` for the extracted local words, as in `KPTraceCoverData.tameWord_supported`. Extend the local scalar products along the embedding and apply `HasKPSectorWeights.supportedMoment`. Reindex the finite product and use `kpCornerWord_prod` to obtain the sum of the original weights times the evaluations of the full word.

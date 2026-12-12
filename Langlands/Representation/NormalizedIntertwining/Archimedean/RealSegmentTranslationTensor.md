# Exterior tensor representations for real segment translation

For the translation in Mœglin–Waldspurger I.7, printed pp. 629–633, the finite-dimensional shift can be realized using tensor powers of \(\bigwedge^p\mathbb C^n\) tensored with its dual. `translationTensorRep` constructs this representation of complex GL from exterior power functoriality and the dual action. The tensor basis chooses one size-\(p\) subset for each exterior factor and one for each dual factor.

`realSegmentTranslationTensor` computes the action of diagonal exponential matrices on this basis. An index contributes once for each occurrence in a chosen exterior subset and with the opposite sign for each occurrence in a dual subset. These are the coordinates in `exteriorTranslationWeight`.

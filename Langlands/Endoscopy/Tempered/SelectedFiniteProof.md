# Normalization at the distinguished finite place

`Langlands.Endoscopy.Tempered.selectedFinite` first obtains preservation of the source Haar measure under the inverse involution. In each alternative of `FiniteLocal.Selection` the given involution preserves the measure, and it equals its inverse. `packetOrbits` therefore converts the distinguished orbital rows into the required projected comparison with the two target charts. The parts of each row at the auxiliary places and at infinity are passed on unchanged.

`finiteWeak` gives the formula on extended tests, the nonvanishing on an average and a single scalar for the projected and ambient comparisons. Sending these two comparisons to `selectedSupport` proves that this scalar is one, supplies the normalized test and returns both equalities. Finally, the uniqueness clause of `finiteWeak` identifies any other projected scalar with one when every original source test has a match.

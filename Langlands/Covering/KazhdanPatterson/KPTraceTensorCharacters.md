# Local characters of the normalized adelic tensors

The product formulas of `KPTraceAdelicTensor` restrict a quotient central character to one local centre at a time. This module identifies the resulting characters with the ones used for matching.

For positive rank, `kpTrace_single_scalar` identifies the image of a local scalar in adelic GL by evaluating at every place. `kpTrace_linear_restriction` treats an idele character trivial on the positive real ideles. At a local scalar $a$ the restriction of its norm-one character is its value on the idele supported at that place with value $a$. Indeed, the correction in determinant norm normalization is a positive real idele, so its character value is one. This works at finite and infinite places.

For a continuous group isomorphism $G\simeq P\times M$ with $P$ commutative, `kpTrace_descend_character` descends a continuous central character trivial on the first factor to the centre of $M$. The proof evaluates the original character at the section with first coordinate one and splits a general central element into two factors.

For `KPTraceCoverData` of positive rank, `kpTrace_compatible_of_power` packages the conditions on the two global characters from `WeilHilbertSymbol.exists_trace_central_characters` as `IsKPCompatibleCentralCharacter`. The finite and infinite formulas for `placeCentralPower` identify the two local sections in that definition. `exists_kpTrace_quotient_character` descends the covering character, since the lifted split centre lies in the automorphic subgroup. The descended character still has the prescribed coefficient values. At each finite place, transporting the tensor restriction by the inverse twisted equivalence yields `kpFixedCentreRestriction` of the original character. This last assertion follows by identifying the single-coordinate embedding after transport with the twisted adelic embedding, as proved in `kpTrace_twisted_single`.

`kpTraceTwistedCentre` is the composite of the inverse twist on centres and the inclusion into the adelic centre at the given finite place. It is the map evaluated in `kpTrace_twisted_single`.

# Identifying the kernel after normalization

`Langlands.Ngo.Local.cameralLoopQuotient` proves `CameralLoopQuotientStatement`: on a branch of the normalized cover it gives the centre formula, the cameral quotient homomorphism on generic characters, and the identification of the kernel of its composite with the loop comparison as the loops of sections with neutral reduction.

The proof obtains a branch and the stabilizer of its closed point from `cameralNormalization`. The normalization theorem gives the finiteness and generic comparison needed to apply `cameralCentre` and `cameralQuotient` on that branch. The latter supplies the homomorphism, the formula on generic characters, surjectivity and the kernel criterion in terms of integral characters on the normalization.

The loop comparison `normalizedLoops` is bijective on the source, so precomposition preserves surjectivity. For the kernel, its section comparison identifies extension of the pulled-back character with equality to the loop of the corresponding section of the normalized model. The theorem `weilReduction` identifies the condition on the reduced character with neutral reduction of that section. Finally `transport_section` uses surjectivity of the presentation on integral points to transfer both conditions on a single witness.

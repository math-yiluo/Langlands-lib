# Squaring an adjacent operator on a compact-finite star average

`WeilHilbertSymbol.kpStarSelectedSquare` gives the square law after star averaging on a dense open set intersected with the source and reflected strips. Here the operator acts on sections by evaluating the normalized intertwiner on the flat family and removing the height at the reflected parameter. Its second application uses the reflected parameter. The assertion assumes section membership for the first output throughout the source strip and for the reverse operation on sections of the conjugate character throughout its strip.

The input is infinite compact-finite, with right periods under the lifted level away from a finite set. The selected places contain this set. The two star data are related by conjugation by the rational lift of the adjacent swap and satisfy the tail hypotheses outside the selection. The chosen representative of the inverse lift also lies in the omitted lifted levels. Under the stated root character, additive character and measure hypotheses, the average of the twice transformed section equals the initial average at every representative lying in those levels. The open dense set may depend on the selection.

## Proof

The lift is involutive, so conjugation carries the second star data back to the first. Pulling back the root array exchanges the two indices, hence the new simple root character is the reciprocal. It has the same finite conductor exponents. At infinity use the canonical presentations of the original character and their inverses for the reciprocal.

`kpStarSelectedTensorValue` supplies a factorization of the first average. `kpStarSelectedInverses` expands its selected factor using an interpolation grid with simultaneous local inverses. `kpSelectedTensorSquare` then gives an open dense set on which the square can be computed from the forward and reverse tensor formulas. The two strip inequalities at the adjacent root give the lower and upper bounds required there.

`kpNormalizedFlatCompactTranslation` preserves the input periods, so `kpStarSelectedTensorValue` applies again to the first untwisted output with the same selection and the inverse representative. Reflection negates both the real shift and the spectral gap. Thus `kpHeckePairedEpsilon` computes the product of the two epsilon factors as the squared covolume times the selected conductor norm. This is the scalar identity required by the tensor square, which gives the asserted equality.

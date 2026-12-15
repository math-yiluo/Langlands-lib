# Compact labels in a finite direct sum

The setting is that of `VoganCharacterData.IsRefinedStandardDecompositionWithLabels`.
The relation on fine compact types comes from Vogan, *Representations of Real
Reductive Lie Groups* (1981), Definition 4.4.9 and Theorem 4.4.10, printed
pp. 199–200. The transferred types and the refined standard summands are
those of Theorems 6.5.9–6.5.10 and Definition 6.5.11, printed pp. 400–404.
The results here are algebraic consequences of the stated occurrence,
transfer and multiplicity hypotheses.

## Locating a label

For a direct sum $X=\bigoplus_i Y_i$ of pair modules,
`IsPairModuleDirectSum.compactIntertwinerEquiv` identifies the space of
compact intertwiners from a fixed type into $X$ with the product of those
into the $Y_i$. The sum map of the direct sum intertwines the compact
action. Its inverse therefore does too. Taking components after applying
the inverse gives the forward equivalence, with inverse given by summing
a family of intertwiners through the inclusions.

`unique_piece` proves that a type of multiplicity one in $X$ occurs in
exactly one $Y_i$, there with multiplicity one. Pick a nonzero coordinate
of a generator of the product. Testing on families supported in that
coordinate shows that its value spans. Testing on a family supported in
another coordinate forces the scalar multiplying the generator to vanish.

## The quotient of labels

`VoganCharacterData.refined_of_transfer` assumes the inducing decomposition,
cohomological inductions, direct sum, and representative and transfer data.
Each fine label must occur in some inducing piece, and each inducing piece
must contain a fine label. Assume that each transferred label occurs once
in the ambient module and occurs in a given piece whenever its fine label
occurs in the corresponding inducing piece.

Assign each label to the unique piece just proved to contain its transfer.
The coverage hypotheses make this assignment surjective and ensure that
the inducing piece at this index contains the fine label. Thus equality
of assigned indices is exactly co-occurrence in an inducing piece. The
quotient by the kernel of the assignment is in bijection with the set of
indices. These witnesses give the refined decomposition.

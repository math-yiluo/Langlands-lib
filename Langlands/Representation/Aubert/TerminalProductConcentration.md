# Concentration of the matrix complex for a binary product

Let the two positive ranks be `a` and `b`. For finite length factors with
`SupportAt` in degrees `i` and `j`, `SupportAt.productHomology` proves that
all cycles in degrees other than `i + j + 1` are boundaries for the actual
normalized product. The extra cut separates the two lists of blocks.

`VanishesAbove` requires the degree spaces themselves to be zero above
a bound. The identity map of a zero representation is zero, so functoriality
of the degree maps proves this condition for zero input. For an exact input
sequence, exactness in each degree makes the first map surjective whenever
the last space is zero. Thus vanishing for both ends implies vanishing for
the middle term.

`SupportAt.productVanishesAbove` applies the finite length induction of
`MixedTerminalClass` to each factor. A zero factor gives a zero product,
and exactness of binary products handles extensions. For irreducible inputs,
the two cuspidal presentations give a product presentation, so concentration
on that support gives the required degree bound. Below the bound, exactness
is already part of `SupportAt.productClass` in `MixedTerminalProduct`.
The two arguments together give the claimed homology concentration.

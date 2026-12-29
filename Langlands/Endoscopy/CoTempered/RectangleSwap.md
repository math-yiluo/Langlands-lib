# Swapping the reversed row induction

For a supercuspidal representation $R$ of $\mathrm{GL}_r(F)$ and a word
of nonnegative integers, `product` is normalized parabolic induction of
the corresponding twists of $R$ by powers of the absolute value of the
determinant. The words `rows` and `columns` are defined in
`RectangleWords`. Taking $R=\nu^{-a/2}\rho$ implements their centering.

`reverse_rows_iso_columns` gives an isomorphism from the product for the
reverse of `rows` to the product for `columns`. By `reorder_reverse_rows`
it suffices to preserve the existence of such an isomorphism when
interchanging adjacent entries $x,y$ with $x+1<y$. The result
`twoSupercuspidalNonadjacentProductIrreducible` applied through
`uniform_two_isIrreducible_of_nonadjacent` gives irreducibility for
the product in order $y,x$. Then `segmentFactor_swap_of_isIrreducible'`
supplies the two-block isomorphism. Take its inverse and lift it to all
the factors by `uniform_adjacentSwap`. Composing with the isomorphism
already constructed proves the induction step.

This is an internal application of the Library's two-factor results.
Only existence of the isomorphism is used, with no normalization of the
individual exchanges.

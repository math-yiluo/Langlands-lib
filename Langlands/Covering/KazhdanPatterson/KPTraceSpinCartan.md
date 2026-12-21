# Cartan decomposition and transpose symmetry on the real spin cover

`RealSpinCover.diagonalSet` is the range of the canonical lift of the
positive diagonal matrices, parametrized by the logarithms of their entries.
This is an internal choice of middle factors for the compact symmetry argument.

`cartan` expresses every element as $k a l$ with $a$ in this set and $k,l$
in the full preimage of the orthogonal group. Take real singular frames of
the projected matrix and lift the right frame. Solving the desired identity
for the left factor fixes any central ambiguity. The product $k l$ has
positive determinant whenever the original element does.

For positive rank, `radial_orthogonal` moves any lifted orthogonal factor
around a spin radial function. A positive factor is in the image of spin,
and a negative one is a spin element times a lift of a coordinate reflection.
These are precisely the two cyclic symmetries in the radiality assumption.

If the function vanishes off the positive determinant subgroup,
`radial_transpose` proves invariance under lifted transpose. On a positive
Cartan product the two evaluations reduce to $l k$ and $(l k)^{-1}$ times
the same diagonal lift. The diagonal formula for spin radial functions and
invariance of the real spin trace under inversion give equality. Transpose
preserves the negative determinant component, where both values vanish.

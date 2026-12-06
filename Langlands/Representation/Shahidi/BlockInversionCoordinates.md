# Inversion coordinates of the two-block swap

For source block sizes \(a,b\), the inverse of `blockWeylPermutation a b`
sends the source order to the exchanged order. Its inverted positive
roots join the first source block to the second. The roots of the
integration unipotent, which use the inverse permutation to test
inversion, join the first exchanged block to the second.

`intertwiningRootEquiv` identifies the integration roots with
\(\operatorname{Fin}(b)\times\operatorname{Fin}(a)\).
The coordinate map `inversionCoordinates` therefore builds the upper
unipotent with the given rectangular matrix in its off-diagonal block,
as stated by `inversionCoordinates_symm_eq_intertwiningUnipotent`.
The proof computes the permutation on each coordinate interval and
compares the four matrix blocks of the inverse coordinate map.

This identifies the inversion-root description of the domain with the
rectangular \(U'\) in F. Shahidi, *Fourier transforms of intertwining
operators and Plancherel measures for GL(n)*, §0, pp. 71–72,
equations (0.1)–(0.3).

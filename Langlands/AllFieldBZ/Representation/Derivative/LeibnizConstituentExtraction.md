# Actual constituents and finite length in the Leibniz filtration

`leibnizSmoothPiece` realizes a Leibniz graded piece as the smooth product
of two factor derivatives, transported to the prescribed rank. The
filtration supplied by `generalLinearDerivativeLeibnizFiltration` and
extraction of irreducible subquotients from filtered objects show that each
irreducible subquotient of the derivative occurs in one of these pieces.
If all factor derivatives have finite length, `binaryProductExactLength`
gives finite length of each piece, and induction along the filtration gives
finite length of the full derivative.

The filtration formalizes the derivative rule of Bernstein and Zelevinsky
(1977), §4.5, printed p. 455, `bernstein-zelevinsky-1977-induced-i`,
SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.

# A basis of invariant polynomial one-forms

Let $P$ be a finite reduced based root datum on finite free lattices, $k$ a
field satisfying `GoodCharacteristic k b`, and $X$ the whole character
lattice. Put $V=k\otimes_{\mathbb Z} X$, $S=\operatorname{Sym}_k V$ and
$C=S^W$. For every homogeneous polynomial presentation `F : ToralGenerators k P`,
`ToralInvariantFormsStatement` asserts the existence of a $C$-basis of
$(S\otimes_k V)^W$ whose images in $S\otimes_k V$ are exactly $dF_i$.
The indices run through `Fin (Module.finrank ℤ X)`, retaining all central
directions. For an empty root system this is the ordinary polynomial ring,
and in rank zero the asserted basis is empty.

This is a derived invariant-theoretic input to the comparison of the two
dimension formulas of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), Proposition 3.7.5 and Corollary 3.8.3, pp. 47 and 49. Its algebraic
motivation is Cramer's rule. The squared Jacobian identity identifies the
square of the denominator up to a unit with the root product. The same
product divides the square of every numerator by invariant row divisibility.
In a polynomial unique factorization domain this gives divisibility of the
numerators by the denominator. Uniqueness then forces the polynomial
coefficients to be invariant. The statement makes no assumption that the
module of one-forms is free.

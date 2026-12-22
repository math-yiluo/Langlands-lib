# Diagonal tori on paired outer coordinates

`OuterDiagonal.diag N r R` maps a split torus of rank $r$ to the general
linear group over $R$. The intended range is $2r\leq N$. The formula
extends the entries $t_0,\ldots,t_{r-1}$ by ones and divides this list by
its reverse. Thus the last $r$ entries are paired inverses, and the middle
$N-2r$ entries are one. This is the diagonal action on the hyperbolic
pairs in classical groups, as in AGIKMS §§1.1–1.2 and Appendix A.3. The
lemmas here derive its scheme properties directly from the matrix formulas.

The formula is a natural homomorphism on test points. The determinant is
one since reversal permutes the factors in the product. Under $2r\leq N$,
reading the first $r$ entries recovers the torus point, proving monicity.
For any integer exponents $e$ which reverse to their negatives and vanish
on the middle block, `weight_diag` identifies the cocharacter obtained by
using the first $r$ exponents with the diagonal cocharacter of $e$ in the
ambient group.

`generic` concerns a group with an affine structure morphism locally of
finite type over a field, a torus map into it and a monomorphism to the
general linear group through which this action is realized. Choose exponents
$r,\ldots,1$, followed by zeros and then $-1,\ldots,-r$. Equal exponents
imply equal diagonal torus entries. Consequently the block Levi of this
cocharacter centralizes the torus after every refinement of every test.
The reverse inclusion follows from factorization of the cocharacter through
the torus. Both centralizers pull back along the monomorphism, so their
equality gives genericity by the Lie weight criterion in
`RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer`.

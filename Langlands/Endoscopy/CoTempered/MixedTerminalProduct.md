# Opposite induction and subquotients of terminal products

Consider positive ranks $a,b$ and finite-length smooth complex
representations $A,B$ of the corresponding general linear groups, each a
subquotient of a normalized induction from a finite-length quasicuspidal
Levi representation. Write $i,j$ for the two Levi block counts minus one,
$\times$ for normalized induction and $T_k$ for the actual degree $k$
terminal quotient of the matrix cut complex.

`GLComplex.oppositeTerminals` is the finite-length object
$T_j(B)\times T_i(A)$ transported from rank $b+a$ to rank $a+b$.
`SupportAt.oppositeClass` proves

$$
[T_{i+j+1}(A\times B)] = [T_j(B)\times T_i(A)].
$$

This is the class comparison underlying the binary case of AGIKMS,
Theorem B.2.3(5), printed p. 159. `SupportAt.oppositeEquiv` obtains the
actual equivariant isomorphism if one side occurs as a subquotient of the
other. This includes the case of a surjection from the reversed product.
`SupportAt.oppositeEquivOfSimple` gives the same conclusion if either side
is irreducible. In the reducible case, including the mixed middle term,
the subquotient hypothesis still requires a separate argument.

## Proof

`SupportAt.productClass` proves the terminal resolution and adjusted class
at degree $i+j+1$. It inducts in both variables by `SupportAt.inductionOn`.
A zero factor gives a zero product by bilinearity of the exact class
product and the length formula. For two irreducible factors,
`SupportAt.cuspidal` provides ordinary supercuspidal presentations.
Concatenating them adds the two block counts, giving the extra cut in the
degree. The result then follows from `SupportAt.terminalClass`. Both
induction steps use exactness of normalized induction in the varying
factor and `TerminalClass.middle`.

For the class comparison, `adjustedHomogeneousMultiplicativity` now
identifies the terminal class with the product of the two terminal classes.
Commutativity in the graded group reverses these factors, and
`gradedInclusion_rankCast` implements the rank change. The homogeneous
inclusion is injective.

Finally `equiv_of_subquotient_of_classEq` writes a subquotient as a quotient
of a submodule. The two modules being compared have the same finite length
by equality of classes. The lengths of the kernel of the quotient and the
cokernel of the inclusion consequently sum to zero, making both maps
bijective. In the irreducible case the criterion
`ofRepresentation_eq_irreducible_iff` applies directly.

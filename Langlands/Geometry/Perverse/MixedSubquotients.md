# Mixed perverse subquotients

Let $X$ be a separated finite type scheme over a finite field, with
$\ell$ invertible on $X$. Fix an embedding of the coefficient field into
$\mathbf C$. For a monomorphism $A\to B$ in the middle perverse heart,
`MixedSubquotientsStatement` says that mixedness of $B$ implies
mixedness of $A$. For an epimorphism $A\to B$, mixedness of $A$ implies
mixedness of $B$. Composing the two implications covers subquotients.
The arrows are taken in the ambient arithmetic perverse heart and
`ArithmeticMixed` tests the underlying complexes by Weil realization.

This is the middle perversity case of Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, §5.1.7(ii), p. 126, using the fixed embedding
convention of `WeilMixed`. The reduction in §§5.1.3–4, pp. 124–125,
uses restriction to a smooth open and induction on a closed complement.
The statement does not specify the weights of the subquotients.

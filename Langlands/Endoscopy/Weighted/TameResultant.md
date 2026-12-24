# Reduced discriminant on the quotient by a root subsystem

Let $H$ be a root subdatum of a finite reduced root datum $G$ on the same
lattices. Suppose the character lattice $X$ is free and the order of $W_G$
is invertible in the field $k$. Write $A=\operatorname{Sym}_k(k\otimes X)$,
$B=A^{W_H}$ and $D_G,D_H$ for the products of all root forms of $G,H$.

`TameResultant.exists_of_unit` constructs a `TameResultant k G H`.
The theorem `Langlands.Ngo.complementaryRoots` gives a set $S$ consisting
of one root from each opposite pair outside $H$. It also gives the
invariance of $R=\prod_{x\in S} x$ under $W_H$ and the identity
$$
D_G=(-1)^{|S|}D_H R^2.
$$
Here a character in a product denotes its linear form in $A$. The two
squarefreeness assertions concern $R$ in $A$ and $D_H R$ in $B$.

By `RootFactors.of_unit`, the linear forms of $S$ are prime and no two
distinct ones divide one another. If $R$ divides a power of $a$ in $A$,
each factor divides $a$. Induction on subsets of $S$ shows that their product
divides $a$, since each new factor divides the quotient by all preceding
factors. This proves the first assertion.

For the second, suppose $D_H R$ divides a power of $a\in B$. We prove that
$D_G$ divides $aR$ in $A$. For a root outside $H$ the corresponding linear
form divides both $a$ and $R$. For a root of $H$ its form $l$ divides $a$,
and the reflection sends $a/l$ to its negative. The reflection acts trivially
modulo $l$, so $a/l$ vanishes modulo $l$ since two is invertible whenever
there is a root. Thus every root form has square dividing $aR$. As in
`Langlands.Ngo.ToralDiscriminantProof`, induction removing a root and its
opposite at each step now gives divisibility by the full product. Primality
and separation ensure that no other root uses either of those two factors.

All products are nonzero. Cancelling $R$ in the displayed factorization
gives $D_H R\mid a$ in $A$. The quotient is invariant by cancellation, so
this holds in $B$ as well. This proves radicality and hence squarefreeness
of $D_H R$ there.

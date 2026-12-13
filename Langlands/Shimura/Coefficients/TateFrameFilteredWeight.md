# Filtered weights in a local Tate frame

Let $A$ be a finite-dimensional simple rational algebra with involution,
$L$ a field of local coordinates and $K$ the field of a coefficient
representation. Fix a field $S$ over $K$, a rational algebra homomorphism
$\phi:L\to S$, and compatible embeddings into $\mathbb C$.
`complexTateFrame` converts an $L$-linear frame $c:L\otimes_{\mathbb Q}A\simeq V$
into a complex frame with source
$\mathbb C\otimes_K(K\otimes_{\mathbb Q}A)$ and target $\mathbb C\otimes_L V$.
It contracts the tensor tower through $K$, expands through $L$, and extends $c$.
On an element of $L\otimes_{\mathbb Q}A$ mapped through $\phi$ and the complex
embedding, changing towers gives $1\otimes_L x$. Multiplicativity and the
pure tensor formula thus transport right multiplication to the complex frame.

`AlgebraicRepresentation.isWeilNumber_of_filteredTateFrame_pow` considers
local similitudes $a,b$ and a positive integer $d$. Assume $a^d,b$ have
multipliers $q^d,1$ for an integer $q>1$, and $b$ acts trivially on the
coefficient space over $S$. In the local frame assume that right multiplication
by $a^d$ and the difference of right multiplication by $b$ from the identity
have a square-zero filtration whose kernel has the semiabelian weights for
$q^d$ after extension to $\mathbb C$. Then a representation of rational
scalar weight $w$ over the infinite field $K$ gives eigenvalues of weight
$w$ for $q$ on the complex extension of the coefficient action of $a$.

Naturality of the representation gives the scalar extension comparison for
both eigenvalues and the trivial action. The rational algebra stays
semisimple over $\mathbb C$ because its centre is a finite separable field
extension of $\mathbb Q$. The tensor tower isomorphism transfers this to
the iterated extension. Extend the square-zero filtration to the complex
numbers and use the right regular frame criterion of
`SimilitudeRightFilteredMonodromy` for $a^d,b$. Finally apply descent of
Weil weights along positive powers to the coefficient operator of $a$.

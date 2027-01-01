# Proof by diagonal interpolation and transvections

Take $K=\mathrm{SU}(2)$. The unitary equations are closed and the entries of a unitary matrix have norm at most one. Intersect with the closed determinant-one condition to obtain compactness. `deligneCompact_unitary` records the unitary condition on every element of $K$. Forgetting that condition gives `deligneCompact`.

The restriction of a regular function to $D(z)=\operatorname{diag}(z,z^{-1})$ becomes a polynomial after multiplication by a suitable power of $z$. This follows by induction on the polynomial in the matrix entries. The unit circle contains the infinite image of the injective map $x\mapsto(x+i)/(x-i)$ on real numbers. After clearing the two denominators, polynomial interpolation therefore extends equality on $K$ to the whole diagonal torus. It follows that $H$ contains the torus.

The rotations with first columns $(3,4)/5$ and $(4,-3)/5$ belong to $K$. Their product with $D(3/4)$ inserted between them is the upper transvection with coefficient $-7/12$. Conjugation by $D(z)$ multiplies this coefficient by $z^2$, giving all nonzero coefficients by algebraic closure. The identity accounts for zero. A quarter-turn conjugates upper transvections to lower ones with negated coefficients. The transvection induction principle for $\mathrm{SL}_2$ gives the result.

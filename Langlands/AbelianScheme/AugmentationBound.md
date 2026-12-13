# Length bound from the cotangent space

Let $B$ be a finite-dimensional commutative algebra over a field $K$ with an augmentation $r:B\to K$ and kernel $I$. If $q>0$ and $b^q=0$ for every $b\in I$, then
$$\dim_K B\le q^{\dim_K I/I^2}.$$
This elementary bound will apply to the coordinate algebra of a finite group scheme with trivial iterated Frobenius.

The ideal $I$ lies in the nilradical and is finitely generated since $B$ is Noetherian. Thus $I$ is nilpotent. Lift a basis of $I/I^2$ to elements $x_i$ of $I$. The ideal $J$ they generate satisfies $I\subset J+I^2$ by expanding each cotangent class in that basis. As $I$ lies in the Jacobson radical, Nakayama gives $I=J$.

Let $P$ be the vector space spanned by the monomials in the $x_i$ with each exponent strictly below $q$. It contains $1$ and is closed under multiplication by each $x_i$, since a monomial reaching exponent $q$ vanishes. We prove $B=P+I^l$ by induction from $l=0$. Given the equality for $l$, every multiple of an $x_i$ belongs to $P+I^{l+1}$ by decomposing its coefficient. This also holds for all of $I$ by ideal span induction, keeping track of arbitrary multiples. Subtracting the scalar given by the augmentation proves the next equality. Nilpotence now gives $B=P$, so counting the spanning monomials proves `augmentation_bound`.

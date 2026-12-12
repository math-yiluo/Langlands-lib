# Roots of a regular power

`Langlands.KazhdanPatterson.EllipticStar.eq_scalar_mul_of_pow_eq` shows that if $x$ is regular elliptic and $x^n$ is regular semisimple, every solution of $t^n=x^n$ has the form $a x$ for $a\in\mu_n(F)$. The rank and exponent are positive, and $F$ contains a primitive $n$th root of unity.

This observation for the character sum follows from the commutativity of the centralizer of $x^n$. The element $B=t x^{-1}$ commutes with $x$ and has $B^n=1$. Its minimal polynomial divides the split polynomial $X^n-1$, giving an eigenvector over $F$ with eigenvalue $a$ satisfying $a^n=1$. Irreducibility of the characteristic polynomial of $x$ makes the vector cyclic for $x$. Commutation implies that $B$ acts by $a$ on every column of the resulting basis matrix.

# First derivatives of a covariant map

Let $\mathfrak b\hookrightarrow\mathfrak g$ be an inclusion of finite dimensional complex Lie algebras and let $W$ carry a representation $\pi$ of $\mathfrak b$. The lemma `VoganLieFree.covariant_first` extends any linear map $p:\mathfrak g\to W$ vanishing on $\mathfrak b$ to a linear map $f:U(\mathfrak g)\to W$ with $f(1)=0$ and
$$
 f(\iota(Z)u)=\pi(Z)f(u) \qquad (Z\in\mathfrak b).
$$
Here extending means $f(\iota(X))=p(X)$. Choose a complementary basis $a_i$. On complementary PBW monomials of exponent $e$, prescribe $\sum_i e_i p(a_i)$ and use `pbwLeftCoinduction`. The prescriptions at exponents zero and the individual unit vectors give the required values on $1$ and the complementary basis. On $\mathfrak b$ the result follows from covariance and the value at $1$.

For the compact Levi inclusion, `CompactJet` records a linear retraction onto $\mathfrak k$ together with such an $f$ for $W=\mathfrak k/\mathfrak b$ with its adjoint action. The prescribed first derivative is minus the retraction followed by the quotient. This choice of sign compensates for the negative term in the action on a Hom space when inserting a compact tangent vector in an exterior product. `exists_compactJet` uses a vector space splitting and the lemma above.

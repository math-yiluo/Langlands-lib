# Rational parameters for invertible ℓ-adic maps

Let $U$ be a rational vector space and $V,W$ vector spaces over $\mathbb Q_\ell$. Consider a linear family of maps $f(z):V\to W$ with $z\in\mathbb Q_\ell\otimes_{\mathbb Q}U$. For bases indexed by a common finite type, `rationalMatrices` takes $u\in U$ to the matrix of $f(1\otimes u)$.

`matrix_mem_closure` shows that every matrix of $f(z)$ belongs to the closure of this rational image. For a pure tensor this follows from density of $\mathbb Q$ in $\mathbb Q_\ell$ and continuity of scalar multiplication. The closure of the additive subgroup is closed under addition, so tensor induction suffices.

Suppose $V$ is finite dimensional and some $f(z)$ is bijective. Then `exists_bijective` gives a rational parameter $u$ such that $f(1\otimes u)$ is bijective. Postcompose the family with the inverse of $f(z)$ to get endomorphisms of $V$. Their rational matrices have the identity in their closure and hence meet the open set where the determinant is nonzero. Transporting back gives the result. This argument allows the use of rational parameters in a scalar-extended Tate comparison.

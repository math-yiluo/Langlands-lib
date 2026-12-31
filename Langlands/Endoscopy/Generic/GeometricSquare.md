# Twisted conjugacy from ordinary conjugacy of norms

Let $K$ be algebraically closed of characteristic zero and $A$ a finite
dimensional associative unital $K$-algebra. `GeometricSquareStatement`
first asserts that each $a\in A^\times$ has a square root $b\in A^\times$
lying in the subalgebra $K[a]$.

Suppose $S$ is a $K$-linear map on $A$ reversing products and $\theta$
is an involutive group automorphism of $A^\times$ with
$S(u)=\theta(u)^{-1}$ for each unit $u$. For $x,y\in A^\times$,
$$
\exists p\in A^\times,\quad p^{-1}x\theta(p)=y
\quad\Longleftrightarrow\quad
\exists q\in A^\times,\quad q^{-1}(x\theta(x))q=y\theta(y).
$$

This is an algebraic criterion for the geometric classes underlying the
[signed norm comparison](SignedNormFiber.md). The reason for requiring
the square root to lie in $K[a]$ is that a product-reversing linear map
fixing $1$ and $a$ fixes this entire commutative algebra. This permits a
correction to an ordinary conjugator even when the original algebra is
noncommutative. The assertion uses no regularity hypothesis and gives no
rational conjugacy conclusion over a smaller field.

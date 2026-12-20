# A closed condition on all eigenvalues

Let $K$ be an algebraically closed normed field and $S$ a closed subset of $K$. `ToralDensity.isClosed_spectrum` proves that the set of square matrices of a fixed finite size over $K$ whose characteristic roots all lie in $S$ is closed. This lemma is derived directly from the determinant and the factorization of a monic polynomial into linear factors.

If $a$ lies outside $S$, there is a ball about $a$ of radius $r>0$ disjoint from $S$. For any matrix $B$ of size $n$ satisfying the condition, `eval_lower` gives

$$\bigl\lVert\det(aI-B)\bigr\rVert=\prod_{i=1}^n\lVert a-\lambda_i(B)\rVert\ \geq\ r^n,$$

where the roots are counted with multiplicity. The proof uses `Polynomial.Splits.eval_eq_prod_roots_of_monic` and compares the factors with the constant multiset of $n$ copies of $r$. If $a$ were a root for a matrix $M$ in the closure, continuity of the determinant would put a matrix $B$ satisfying the condition in the open set where the left side is strictly less than $r^n$. This contradicts the bound.

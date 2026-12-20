# Finite field points of a geometrically integral affine variety

For a finite field $k$ and a finite type $k$-algebra $A$, suppose $\Omega\otimes_k A$ is a domain for an algebraic closure $\Omega$ of $k$. The predicate `AffinePointEstimate` asserts the existence of $e\in\mathbb N$ and $C>0$ such that, for every finite field extension $L/k$ of cardinality $Q$,
\[
\left|\#\operatorname{Hom}_{k\text{-alg}}(A,L)-Q^e\right|
\le C Q^{e-1/2}.
\]
The theorem `affinePointEstimate` establishes this bound. It follows that $A$ has points over every sufficiently large finite extension. In particular, for any positive $d$ there is a point over an extension of degree $dm+1$ for some $m\ge 0$.

First, for any field extension $L/k$, embed $\Omega$ in an algebraic closure $E$ of $L$ over $k$. The algebra $L\otimes_k A$ injects into $E\otimes_k A$ by flatness. The latter is a domain by associativity of base change and the tensor product theorem over algebraically closed fields applied to $E$ and $\Omega\otimes_k A$ over $\Omega$.

Use `LangWeil.Slicing.langWeil_ring` with the family estimate obtained from `LangWeil.familyLangWeilOfPlaneCurve` and `LangWeil.planeCurveHasseWeil`. The field base has just one prime. The fibre ring there is a finite type domain over a field, so its Krull dimension is a natural number $e$ and it has pure dimension $e$. The domain assertion for arbitrary scalar extensions gives the required prime nilradicals.

When $Q>C^2$, the error term is strictly smaller than the main term. If $N$ is an integer greater than $C^2$, even the extension of degree $dN+1$ has cardinality at least $N$. The degree constraint permits a prescribed automorphism of order $d$ to survive passage to an extension in the twisted point argument for Frobenius comparison, motivated by Ngô §8.8.3.

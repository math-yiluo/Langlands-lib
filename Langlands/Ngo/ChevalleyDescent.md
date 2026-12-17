# Descent of an integral function

These commutative algebra lemmas serve the proof of Chevalley restriction. They give a criterion for a value in an extension field to come from the original normal domain.

Let $e:C\to L$ be an injective map of $k$-algebras into a field. Suppose that $C$ is integrally closed, that $t\in L$ is integral over $e(C)$, and that any two $k$-algebra maps from $L$ to the same commutative $k$-algebra agreeing on $e(C)$ also agree on $t$. Then `descend` gives $c\in C$ with $e(c)=t$.

Indeed, put $K=\operatorname{Frac}(e(C))$. The two maps $L\to L\otimes_K L$ agree on $e(C)$. Hence $t\otimes1=1\otimes t$, so $t$ belongs to $K$ by the field equalizer lemma in `Langlands.GroupScheme.Torus.CocharacterCoefficientDescent`. Integrality descends along the embedding of $K$ in $L$, so integral closedness gives the conclusion. Using a tensor product allows nilpotents in the test algebra.

For the application, `symmetric_normal` identifies a symmetric algebra over a field with a polynomial ring using a basis. This gives integral closedness by unique factorization. Likewise `tensor_domain` identifies its scalar extension to a domain with a polynomial ring over that domain.

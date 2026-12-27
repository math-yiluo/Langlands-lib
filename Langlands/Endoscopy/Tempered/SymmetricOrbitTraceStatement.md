# Traces from signed root orbits

`SymmetricOrbitTraceStatement` gives a counting step for the descent of
root-space forms in AGIKMS, Appendix D, proof of Lemma D.3.1, p. 187.
Over an algebraic closure $K$ of a characteristic-zero field $F$, let a
Galois-stable finite root set $R$ contain $\alpha\ne-\alpha$. Let $E/F$
be finite in $K$ and fixed pointwise by every automorphism stabilizing
$\{\alpha,-\alpha\}$. Then $2[E:F]\leq |R|$.

If also $|R|\leq 2[E:F]$, take $x\in E$ and a function $f$ on the ambient
additive group with values in $K$ such that both $f(\sigma\alpha)$ and
$f(-\sigma\alpha)$ equal $\sigma x$ for every Galois automorphism. Then

$$
\sum_{\beta\in R} f(\beta)=2\operatorname{Tr}_{E/F}(x)
$$

in $K$. The factor two counts the two orders of the opposite-root pair.
This applies to a symmetric orbit once the reverse dimension bound has been
established from the rational root coordinates. It requires neither a
continuity hypothesis on the action nor a choice of orientation of the pairs.

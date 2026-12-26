# Computing one multiplicity after an exact functor

Let $A$ be an admissible smooth complex representation of finite length of a local group $L$. Let $f$ record its Jordan–Hölder counts on all the admissible irreducible classes of $L$. Fix a functor $\Phi$ on smooth representations preserving short exact sequences of finite-length objects and a target representation $T$ for the output group. For every $\pi$ in the support of $f$, assume a composition series of $\Phi(L.\mathrm{model}(\pi))$ with $w(\pi)$ factors equivalent to $T$.

`StarExactCountsStatement` gives a composition series of $\Phi(A)$ whose count of $T$ is
$$
\sum_{\pi\in\operatorname{supp}(f)} f(\pi)w(\pi).
$$
The sum is expressed by `Finsupp.linearCombination`. The target may be a representation in a different universe. The assumptions require neither global finite-length preservation by $\Phi$ nor counts at classes outside the support for its images.

This internal multiplicity calculation is motivated by the derivatives of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, and their use in §7. Taking the functor to be normalized Jacquet restriction allows one to compute a projected count after an induction by summing over its constituents.

# Extending a middle cut across a closed complement

For $K$ in `Db ℓ X` and $n\in\mathbb Z$, `HasMiddleCutFor ℓ K n` asserts existence of a distinguished triangle in the ambient derived category
$$
 A\longrightarrow K\longrightarrow B\longrightarrow A[1]
$$
with $A,B$ bounded constructible, $A$ satisfying `le ℓ X n` and $B$ satisfying `ge ℓ X (n + 1)`. Quantification over $K$ gives exactly [the fixed cut condition](TStructure.md).

`OpenClosedCutStatement` concerns a scheme $X$ of finite type over a field of characteristic different from the prime $\ell$. Let $j:U\to X$ be an open immersion and $i:Z\to X$ a closed immersion whose images are complementary. If $j^*K$ has a cut at $n$ and every object of `Db ℓ Z` has a cut at $n$, then $K$ has a cut at $n$. The assertion needs neither a separation hypothesis on $X$ nor a specified scheme structure on the closed complement.

This internal reduction is designed for induction on closed subsets with an open set chosen separately for each complex. The distinction between the two hypotheses matters. On the open one needs to truncate only the restriction of $K$. On the closed part one may need to truncate the restriction of a different object obtained by removing the open upper-degree term by adjunction. The reduction uses the [support criterion for immersions](ImmersionSupport.md) and the definition of the lower bound by orthogonality.

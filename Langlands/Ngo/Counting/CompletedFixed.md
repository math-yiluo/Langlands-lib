# Fixed scalars in the completed maximal unramified extension

`Langlands.Ngo.Counting.CompletedFixedStatement` gives the scalar input for passing from algebraic inertia invariants to Frobenius twists in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145. This is a derived local field result valid in either characteristic.

Let $F$ be a nonarchimedean local field. In the chosen separable closure write $U$ for the fixed field of inertia. Write $L$ for `UnramifiedCompletion.CompletedField F`, the metric completion of $U$ with respect to its inherited absolute value.

There is a unique $F$-algebra homomorphism $j:U\to L$ agreeing with the completion map on the normed model of $U$ and satisfying the following conditions for every `IsFrobeniusLift` relative to inertia. The induced automorphism $\sigma$ of $L$ intertwines $j$ with the restriction of the lift to $U$, and an element of $L$ is fixed by $\sigma$ if and only if it comes from $F$. The fixed scalar assertion refers to the completed field itself, so it applies even to elements whose algebraicity is unknown.

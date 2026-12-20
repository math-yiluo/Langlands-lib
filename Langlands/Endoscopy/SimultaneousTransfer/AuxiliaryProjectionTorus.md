# The stabilizer of a Borel pair

Let $G$ be connected reductive over an algebraically closed field $K$,
and let $T\subset B\subset G$ be a Borel pair with inclusions $j:T\to G$
and $i:B\to G$. Suppose conjugation by $s\in G(K)$ restricts to
automorphisms of both $B$ and $T$. Then `mem_torus_of_preserves_borelPair`
gives a point $t\in T(K)$ with $s=j(t)$. This identifies the element
inducing such an inner automorphism as a torus element, a step toward
showing semisimplicity of its adjoint action. The lemma works in every
characteristic.

## Proof

The factorization of $j$ through $i$ gives inclusion of the corresponding
subgroup functors by `SubgroupFunctor.range_le_of_factor`. The automorphism
of the underlying group scheme of $T$ defines an automorphism of the
commutative group scheme via `Additive.ofMul`. Thus $s$ belongs to
`normalizerPoints j`. The equality expressing preservation of $B$ and
`SubgroupFunctor.range_iso_comp` show that the conjugate of $B$ has the
same subgroup functor as $B$.

By [freeness of the Weyl group action on Borels containing the torus](../../GroupScheme/Absolute/WeylBorelSimplyTransitiveProof.md),
the Weyl class of $s$ is trivial. The third clause of
`weylBorelSimplyTransitive` gives this directly as membership in
`centralizerPoints j`. Using `mem_centralizerPoints` and
`mem_torusCentralizer_base_iff`, we obtain membership in the torus
centralizer functor evaluated at the base. The
[maximal torus centralizer theorem](../../GroupScheme/Absolute/MaximalTorusCentralizerProof.md)
identifies this functor with the range of $j$ on every test scheme.
At the base, `SubgroupFunctor.mem_range` supplies the required $K$-point
of $T$.

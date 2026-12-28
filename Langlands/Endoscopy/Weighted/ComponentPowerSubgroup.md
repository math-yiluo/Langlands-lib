# The subgroup supported on components killed by an integer

Let $G$ be a commutative group scheme locally of finite type over a field $k$. Write $G^\circ$ for the identity component and $\Omega$ for an algebraic closure of $k$. For a natural number $n$, define
$$
G_{(n)}=G\times_{[n],G}G^\circ.
$$
This construction is useful for imposing a degree condition on a rigidified Picard group. If its component group has a finite degree kernel and degree takes values in a torsion-free group, one can use a positive exponent killing the degree kernel. The construction here works without a degree map.

`ComponentPower.group` forms the [group-scheme pullback](../../GroupScheme/SubgroupIntersection.md) using the power endomorphism. Its first projection `inclusion` is both an open and a closed immersion by base change from the [identity component](../../GroupScheme/FiniteTypeIdentityComponent.md). Commutativity follows by monicity of this projection. In particular $G_{(n)}$ is locally of finite type and inherits smoothness whenever $G$ is smooth.

On geometric points the resulting homomorphism `points` is injective and commutes with the action of coefficient automorphisms by naturality. Let $c:G(\Omega)\to G(\Omega)/G^\circ(\Omega)$ be the quotient projection. Then `mem_points` says that $x$ belongs to the image exactly when $c(x)^n=1$. Indeed the pullback condition amounts to the existence of a factorization of $x^n$ through $G^\circ$. This argument applies also for $n=0$, when every component occurs.

Finally `mem_neutral_clopen` proves that any inclusion of groups locally of finite type which is an open and closed immersion preserves and reflects membership in the neutral component on geometric points. The composite of the neutral inclusion of the source with the given immersion has connected source and is again an open and closed immersion. The identity component comparison therefore gives an isomorphism onto the neutral group of the target, compatible with both inclusions. Factorization of a geometric point in either direction follows by composition with this isomorphism or its inverse and cancellation of the monomorphism. The specialization to $G_{(n)}$ is `mem_neutral`.

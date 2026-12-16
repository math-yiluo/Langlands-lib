# Continuity and the conductor of orbit monodromy

`Langlands.Ngo.Local.monodromyConductor` proves
[`MonodromyConductorStatement`](Monodromy.md). The two conductor formulas
come from Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), (3.7.3)–(3.7.4) on printed p. 47 and §5.7
on printed p. 102. The source is `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The proof starts with the given point and its free orbit. It uses a generator
only in the final assertion, where the hypothesis supplies one. Existence of
the geometric lift and factorization through tame inertia are separate issues.

## Open kernel

Write $\pi$ for the monodromy of $x$. By `mem_ker_monodromy_iff`,

$$
\ker \pi = \bigcap_{a\in A}\operatorname{Stab}_{\operatorname{Gal}(\Omega/F)}(x(a)).
$$

Each value $x(a)$ is integral over $F$, so its stabilizer is open in the
Krull topology by `stabilizer_isOpen_of_isIntegral`. An open subgroup is
closed, since its complement is a union of open cosets. Thus even this
possibly infinite intersection is closed. The kernel has finite index
because $W$ is finite. Its complement is therefore a finite union of closed
cosets, proving openness in `isOpen_ker_monodromy`. This gives continuity
for discrete $W$.

## Change of point

The action on functions is on the left, so $x_g=x\circ\rho(g)$ is a right
translate of $x$. If $\sigma(x_g(a))=x_g(\rho(w)a)$ for every $a$, substitute
$\rho(g^{-1})a$ to get

$$
\sigma(x(a))=x(\rho(gwg^{-1})a).
$$

Uniqueness at $x$ forces $gwg^{-1}=\pi(\sigma)$. Conversely, the orbit
equation at $x$ applied to $\rho(g)a$ gives the equation at $x_g$ whenever
$gw=\pi(\sigma)g$. This is `HasFreeOrbit.comp_iff`. Hence `HasFreeOrbit.comp`
gives existence and uniqueness at $x_g$, and `monodromy_comp` identifies
its homomorphism as $\pi'(\sigma)=g^{-1}\pi(\sigma)g$.

For the linear representation $\tau$ on $V$, the identity
$\tau(g)\tau(\pi'(\sigma))=\tau(\pi(\sigma))\tau(g)$ and injectivity of
$\tau(g)$ show that $v$ is fixed by the new image exactly when $\tau(g)v$
is fixed by the old image. `mem_fixedSpace_range_iff` tests this condition
on all $\sigma$, and `fixedSpace_range_conj` expresses the new fixed space
as the preimage of the old one under $\tau(g)$. `LinearEquiv.ofSubmodule'`
restricts $\tau(g)$ to an isomorphism between them. Their dimensions agree,
so subtracting each from $\dim_K V$ gives equal conductors.

## Cyclic image

A vector fixed by $\langle w\rangle$ is fixed by $w$. Conversely, if
$\tau(w)v=v$, the inverse image under $\tau$ of the stabilizer of $v$
contains $w$. As a subgroup it contains all integral powers of $w$ by
`Subgroup.zpowers_le`. This proves `fixedSpace_zpowers`. Substituting
$\langle w\rangle=\operatorname{im}\pi$ gives equality with the fixed
submodule of $\tau(w)$ and hence the formula `generatorConductor τ w`.

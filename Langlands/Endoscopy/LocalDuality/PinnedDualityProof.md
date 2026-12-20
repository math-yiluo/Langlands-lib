# Local duality for the pinned centre and restriction to a maximal torus

`Langlands.Endoscopy.LocalDuality.pinnedDuality` proves
[`PinnedDualityStatement`](PinnedDuality.md). Let $i:T\to G$ be a maximal
torus inclusion in a quasi-split group over a nonarchimedean local field
$F$, and let $K$ be a separable closure. The fixed centre $Z$ of the
pinned complex dual has a finite component group canonically isomorphic
to the character group of $H^1(F,G)$. Under this isomorphism, the map
on components induced by inclusion into the fixed dual torus is pullback
of characters along $i_*:H^1(F,T)\to H^1(F,G)$.

The Lean proof applies [`pinnedDualityReduction`](PinnedDualityReductionProof.md)
to four theorems, with the fields in `Type 0`.

1. [`torusFundamental`](TorusFundamentalProof.md) identifies $X_*(T_K)$
   with $\pi_1(T)$ and gives the formula for maps through a maximal torus.
2. [`maximalTorusQuotient`](MaximalTorusQuotientProof.md) uses this formula
   to identify $\pi_1(G)$ as the quotient of $X_*(T_K)$ by the integral
   coroot span for $i$.
3. [`pinnedCentre`](PinnedCentreProof.md) uses both comparisons to identify
   the invariant complex characters of $\pi_1(G)$ with $Z$. It gives the
   fixed section criterion, a topological group isomorphism $a$ on points
   and the corresponding isomorphism $q$ on components.
4. [`torusRestriction`](TorusRestrictionTheorem.md) gives both local
   dualities, restriction $r$ on invariant characters and the induced
   homomorphism $p_0$ on components with its evaluation formula.

The reduction takes `maximalPinning` at $i$. Its cocharacter lattice is
$X_*(T_K)$ itself, so `LinearEquiv.refl` gives the coordinates. The map
$j=r\circ a^{-1}$ is continuous and injective, and $j(z)(\nu)=z(\nu)$
for each cocharacter $\nu$. The induced map $p=p_0\circ q^{-1}$ satisfies
$p([z])=[j(z)]$. These equalities determine $j$ and $p$.

For any normalized reductive class bijection $b$, use the group law it
transports to $H^1(F,G)$. If $e_G$ is the normalized reductive duality,
the pinned isomorphism is $e=e_G\circ q^{-1}$. For $\kappa=a^{-1}(z)$,
its value $e([z])(x)$ is the evaluation of $\kappa$ on $b(x)$ after
descent to coinvariants and restriction to torsion. This determines $e$
since $r(\kappa)=j(z)$ determines $\kappa$ and every component has a
representative. Applying the restriction formula at $q^{-1}(c)$ gives,
for every normalized torus duality $e_T$ and $x\in H^1(F,T)$,
$$
 e_T(p(c))(x)=e_G(q^{-1}(c))(i_*x)=e(c)(i_*x),
$$
where `schemeH1Map` implements $i_*$.

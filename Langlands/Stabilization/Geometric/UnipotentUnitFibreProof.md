# Comparing two rational lifts

`Langlands.Stabilization.Geometric.unipotentUnitFibre` proves
`UnipotentUnitFibreStatement`. The proof keeps the global and local
component tags in each comparison.

1. Apply `rationalUnipotentOrbit` to each representative. This gives
   central units $p,q$ whose images are the semisimple parts $s_a,s_b$.
2. The embedding of orbital classes into the basis is injective. Hence
   $x_{b,S}$ belongs to the orbit of $x_{a,S}$ and has a presentation
   $E_S(t)h x_{a,S}h^{-1}$ with $h$ in the height domain. The tags agree
   locally. Since $S$ contains every archimedean place, `GlobalKGroup.oneToOne`
   identifies the global components as well. The ratio $z=q p^{-1}$ is
   now a unit for the same outside levels, and $s_b=E(z)s_a$.
3. For any presentation, `translate_parts` uses equivariance and uniqueness
   of the local Jordan factors. It gives
   $s_{b,S}=E_S(t)g s_{a,S}g^{-1}$ and, by cancellation,
   $u_{b,S}=g u_{a,S}g^{-1}$ for the same conjugator $g$.
   Centrality removes $g$ from the first equality. Compatibility of
   the diagonal maps with the torus embeddings gives
   $E_S(q_S)=E_S(t p_S)$. Injectivity yields $t=z_S$. This step does
   not use the height condition on $g$.
4. Use the presentation from step 2 to obtain both comparisons with
   the required $h$. Any other rational unit with the same effect
   on $s_a$ equals $z$ by right cancellation and injectivity of $E$.

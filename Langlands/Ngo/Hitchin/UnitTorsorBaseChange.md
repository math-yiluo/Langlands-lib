# Base change for restricted frames

Consider a cartesian square with vertical maps $p:Z\to Y$ and
$p':Z'\to Y'$ and horizontal maps $q:Z'\to Z$, $b:Y'\to Y$.
Suppose we have groups of units $J,J'$ for the two vertical maps,
comparisons `E,E'` with units, and torsor equivalences `F,F'` as in
`UnitTorsorEquivalence`. Let $i:b^*J\simeq J'$ be an isomorphism
identifying `E'` with `E.baseChange h` on all tests for the given square $h$.
Then `pullIso` identifies the two functors on multiplicative torsors $P$,
$$
  i_* b^* F(P) \simeq F'(q^*P).
$$
Here $q^*P$ uses the canonical identification of the pulled back
multiplicative group with the multiplicative group on $Z'$.
`toClass_pull` deduces the pullback formula for the corresponding line
classes by applying the comparison to the inverse image of a $J$-torsor
and using the counit of $F$.

For a test $T$ over $Y'$, the pulled back torsor on the left evaluates
in $P$ on $T\times_Y Z$. Transport to $T\times_{Y'}Z'$ along
`WeilRestrictionBaseChange.testIso` and invert the bijection for the
right hand side. Naturality in the test lets us evaluate at the identity
to obtain a morphism of schemes. Compatibility of $i$ on units and the
scalar laws on both sides make this morphism equivariant. The conversion
`EquivariantMap.toHom` gives an isomorphism of torsors. `pullMap_points`
records its evaluation formula, which also proves naturality in $P$.

For the canonical group and comparison after base change, `baseChangeIso`
removes the change along the identity group isomorphism. Combining it with
`GmFrameEquivalence.pullIso` gives `linesBaseChangeIso` on line bundles.
`toClass_baseChange` is the corresponding formula on classes. These
comparisons concern each cartesian square separately. The construction is
motivated by varying the spectral cover in the Picard description of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §4.4.1 (p. 59) and §5.1
(p. 90). It requires the indicated equivalences as inputs.

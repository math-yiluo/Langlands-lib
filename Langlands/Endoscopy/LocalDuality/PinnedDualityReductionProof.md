# Transport of local duality to the pinned fixed centre

`Langlands.Endoscopy.LocalDuality.pinnedDualityReduction` proves
[`PinnedDualityReductionStatement`](PinnedDuality.md). Fix a maximal torus
inclusion $i:T\to G$ in a quasi-split group over a nonarchimedean local
field $F$ with separable closure $K$. The proof uses all four hypotheses.

* Apply [`PinnedCentreStatement`](PinnedCentre.md) with
  [`TorusFundamentalStatement`](FundamentalClasses.md) and
  [`MaximalTorusQuotientStatement`](MaximalTorusQuotient.md) to
  `maximalPinning`. Its torus and inclusion are definitionally $T$ and $i$,
  so the cocharacter identification $L$ is the identity. This gives the
  section criterion and the comparisons on fixed points and components.
* Apply [`TorusRestrictionStatement`](TorusRestriction.md) to $i$. This
  gives both local dualities, restriction $r$ on fixed points, its map
  $p_0$ on components and the evaluation rule for the two dualities.

## Fixed points and components

Write $A$ for the group of invariant complex characters of $\pi_1(G)$ and
$Z$ for `pinnedFixedCentre` with the star action of the pinning. Write
$[\,\cdot\,]$ for passage to components. The comparison gives isomorphisms
$a:A\to Z$ and $q:\pi_0(A)\to\pi_0(Z)$ with $q([\kappa])=[a(\kappa)]$.
Finiteness of $\pi_0(A)$ from `ReductiveDualityAt` passes along $q$.

The lemma `pinnedDualityAt_of_comparison` works with any coordinate
isomorphism $L$ satisfying $r(\kappa)(L\nu)=a(\kappa)(\nu)$. For the
chosen pinning this equation follows by evaluating the comparison at
$\nu$. Set

$$
 j=r\circ a^{-1},\qquad p=p_0\circ q^{-1}.
$$

Both factors of $j$ are continuous, and maximality of $T$ gives injectivity
of $r$, hence of $j$. We have $j(z)(L\nu)=z(\nu)$, which determines $j$
since $L$ is surjective. Applying $q$ proves
$q^{-1}([z])=[a^{-1}(z)]$. Consequently $p([z])=[j(z)]$, determining $p$
since every component has a representative.

## Character normalization

Fix any reductive class bijection $b$ satisfying `IsReductiveClassMap`.
Use its transported group law on $H^1(F,G)$ and take the normalized
isomorphism $e_G$ from [`ReductiveDualityAt`](ReductiveDuality.md).
Define $e=e_G\circ q^{-1}$. For $z\in Z$, the point $\kappa=a^{-1}(z)$
satisfies $r(\kappa)=j(z)$. The inverse component formula and
`IsReductiveDuality` give

$$
 e([z])(x)=e_G([\kappa])(x)=\bar\kappa(b(x)),
$$

where $\bar\kappa$ denotes descent to coinvariants followed by restriction
to torsion. Injectivity of $r$ forces every witness for $z$ to equal
$\kappa$. This fixes the value of any competing isomorphism on every
representative and every class $x$, proving uniqueness by extensionality.

Finally, for every normalized torus duality $e_T$, use the restriction rule
at $q^{-1}(c)$ to get

$$
 e_T(p(c))(x)=e_G(q^{-1}(c))(i_*x)=e(c)(i_*x),
$$

with $i_*$ given by `schemeH1Map`.

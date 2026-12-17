# Local torus duality in cocharacter coordinates

`Langlands.Endoscopy.LocalDuality.kappaCharacter` proves
[`KappaCharacterStatement`](KappaCharacter.md) assuming `TorusDualityStatement`.
In Ngô, *Le lemme fondamental pour les algèbres de Lie*, (1.6.3) and
Definition 1.7.1, pp. 15–16, a fixed dual point supplies a character of the
local first cohomology of the centralizer torus. The proof works with any
torus and any supplied equivariant integral chart on its geometric
cocharacters. The intrinsic character normalization comes from the duality
hypothesis.

## From a chart to the component group

Write $D=X_*(T_K)$ and let $L:Y\simeq D$ be the chart. Pullback along
$L^{-1}$ sends a fixed character $\kappa$ of $Y$ to the intrinsic fixed
character $\xi=\kappa\circ L^{-1}$ of $D$. Lean bundles the equivariance
of $L$ in `Representation.Equiv` and uses `fixedDualPullback` for both
maps. Evaluating on each lattice element shows that pullback along $L$
is the inverse.

[`continuous_fixedDualPullback`](FixedDualPullbackContinuity.md) applies
to any intertwining map $f$ of
integral representations. The topology on `fixedDual` is induced by
`coordinates`, and evaluation at $x$ after pullback is evaluation at
$f(x)$ before pullback. Thus the two inverse maps are continuous. Both
preserve the identity and carry its connected component into the identity
component of the other group. Together these inclusions give equality of
the image subgroup with the target identity component. In
`transport_components`, `QuotientGroup.congr` now gives an isomorphism
$p$ on components satisfying $p([\kappa])=[\xi]$.

## The normalized character

Take the intrinsic isomorphism $d$ with `IsTorusDuality` from
`TorusDualityAt` and set $e=d\circ p$. The proof establishes

$$
\operatorname{IsKappaCharacter}(F,K,T,L,\kappa,\chi)
\quad\Longleftrightarrow\quad \chi=e([\kappa]).
$$

Indeed, any witness must agree with $\xi$ at every $L(\nu)$, hence
everywhere by surjectivity of $L$. For each cohomology class $x$,
`IsTorusDuality` gives `HasTorusValue` at $v=d([\xi])(x)$. The witness's
value condition therefore forces $\chi(x)=v$. Conversely, $\xi$ witnesses
the predicate for $d([\xi])$ by the same duality law. This gives existence
and uniqueness for each $\kappa$. Since every component has a
representative, the formula also determines the isomorphism $e$ uniquely.

Finally, keep $\xi$ and its value condition unchanged. For
$L'=L\circ q$ and $\kappa'=\kappa\circ q$, the new coordinate equation
at $\nu$ is the old equation at $q(\nu)$. Every old equation occurs
because $q$ is surjective. This proves the equivalence of predicates for
every $\chi$ without assuming that $q$ commutes with the Galois action.

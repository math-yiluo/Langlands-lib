# Reflection conditions on equivariant maps from a cameral cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, pp. 33 and
35–36, defines $J^1$ by Weyl fixed points in a Weil restriction, then
cuts out $J'$ by Definition 2.4.5. This file treats the split datum on
affine tests and gives the inclusion of group functors. Representability
is a separate assertion.

Let $X$ be the character lattice, $B$ the toral polynomial algebra and
$R=B^W$. For an $R$-algebra $A$, `Cameral.coverRing` is $B\otimes_R A$.
`Cameral.fixed` uses `FixedWeil.pointFunctor` with `toralInvariantAction`
on $B$ and `Local.characterAction` on $X$. A point is an equivariant
homomorphism $X\to (B\otimes_R A)^\times$. The order of tensor factors
agrees with the cameral algebra of a geometric arc.

A geometric point is tested by a ring map $x$ from this tensor product
to an algebraically closed field in the test universe. `ReflectionFixed`
asks for invariance of $x$ under the reflection acting on the first
factor. `RootCondition` excludes $-1$ as the value of the corresponding
root there. By equivariance the reflection takes that root to its
negative, so the value equals its inverse. `rootValue_sq` proves its
square is one. Thus the exclusion implies value one. Conversely, for
any root, good characteristic implies that two stays nonzero in the
target field. This proves `mem_rootPoints_iff`, including the case of no
roots where there are no conditions.

The value-one conditions define a subgroup `rootPoints` since each root
evaluation is multiplicative. A map of test algebras sends points of the
new cover back to points of the old one, preserving reflection fixedness
by `FixedWeil.act_naturality`. This constructs `rootMap`, and hence
`Cameral.rootFunctor` and the natural transformation `Cameral.inclusion`
into `Cameral.fixed`.

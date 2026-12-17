# Fully faithful adjoints on the middle perverse hearts

`Langlands.Geometry.Perverse.openHeart` proves
[`OpenHeartStatement`](OpenHeart.md). The construction takes zeroth
perverse cohomology of extension by zero and of derived direct image.
The proof checks the adjunctions and the invertibility of the unit and
counit on the open subscheme separately.

## Passing the adjunctions to the heart

In `heartAdjoints`, let $J:C\to D$ have adjoints $L\dashv J\dashv R$,
with invertible unit for the first adjunction and invertible counit for
the second. Let $C^\heartsuit$ be the heart of a t-structure on $C$.
Suppose $J$ takes this heart into a full subcategory $P$ of $D$ closed
under isomorphisms. For $A\in P$ assume $LA\in C^{\le 0}$ and
$RA\in C^{\ge 0}$. Write $H^0$ for cohomology in the given t-structure.
For $B\in C^\heartsuit$ there are bijections
$$
\begin{aligned}
\operatorname{Hom}(H^0 LA,B)&\simeq\operatorname{Hom}(LA,B)
  \simeq\operatorname{Hom}(A,JB),\\
\operatorname{Hom}(JB,A)&\simeq\operatorname{Hom}(B,RA)
  \simeq\operatorname{Hom}(B,H^0 RA).
\end{aligned}
$$
The first line uses precomposition with $LA\to H^0 LA$. The last
bijection of the second line inverts postcomposition with $H^0 RA\to RA$.
These are `homology₀ηEquiv` and the inverse of `homology₀εEquiv` in
`WeilConjectures.CategoryTheory.Triangulated.TStructure.Homology`.
Naturality in $B$ lets `adjunctionOfEquivLeft` and `adjunctionOfEquivRight`
construct the adjoint functors on the heart from these object assignments.

## Why the unit and counit are invertible

The unit on $P$ is the composite
$A\xrightarrow{\sim}JLA\to JH^0 LA$. To test the second map, take
$T\in P$ and precompose maps to $T$. By $J\dashv R$ this amounts to
precomposing maps to $RT$ with $LA\to H^0 LA$. Since $RT\in C^{\ge 0}$,
`etaBijective` proves bijectivity by the universal property of truncation
from below, using $\tau_{\le 0}LA\simeq LA$. Both $JLA$ and $JH^0 LA$
belong to $P$. Testing first with the source supplies a left inverse, and
injectivity with the target makes it a right inverse as well. This is
`isoEta`.

Dually, the counit is $JH^0 RA\to JRA\xrightarrow{\sim}A$.
Testing the first map on maps from $T\in P$ reduces by $L\dashv J$ to
postcomposition with $H^0 RA\to RA$ on maps from $LT\in C^{\le 0}$.
Here `epsilonBijective` uses the universal property of truncation from
above and $H^0 RA\simeq\tau_{\le 0}RA$. The two tests in `isoEpsilon`
again give a two-sided inverse. These invertible components prove full
faithfulness of the respective adjoints.

## Applying the construction to an open immersion

Let $X$ be of finite type over a finite field or its algebraic closure,
with $\ell$ different from the characteristic. Then $X$ is Noetherian.
An open immersion $j:U\hookrightarrow X$ has topologically Noetherian
source and is quasi-compact. Thus [`hasMiddleCut`](MiddleTruncationProof.md)
at zero gives the input for [`middleTStructure`](TStructureProof.md) on
both schemes. Their hearts are abelian by `abelianHeartFullSubcategory`.

Take $J=j^*$ on bounded constructible complexes and $P$ the middle heart
on $U$. By [`openRestriction`](OpenRestrictionProof.md), $J$ preserves
both bounds, $j_!$ preserves the upper bound, and the unit on $U$ is
invertible. Since $j$ is separated of finite type,
[`separatedDirectImage`](SeparatedDirectImageProof.md) gives the right
adjoint $Rj_*$, its lower bound for immersions and its invertible counit
for an open immersion. Applying `heartAdjoints` to `extendPull` and
`pullPush` proves `HasFullAdjoints` for `restrictHeart`.

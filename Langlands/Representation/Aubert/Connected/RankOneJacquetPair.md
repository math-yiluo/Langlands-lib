# The two Jacquet layers in relative rank one

Let $p$ be the family of standard Jacquet functors and $i$ the finite sum
of standard inductions on the support stratum of size $t$, with $t+1$ the
ambient number of simple roots. Use `frobeniusSum` for $a:p\dashv i$.
Given `LeviOpposition` with functor $W$ and square $s:W^2\simeq 1$, let
$b:iW\dashv p$ be any adjunction in this direction. Here functor products
are written in order of composition from right to left.

`HasTwoJacquetLayers` asks that the composite

$$WY \xrightarrow{\eta^b_{WY}} piW^2Y
     \xrightarrow{pi(s_Y)} piY$$

be a kernel of $\epsilon^a_Y:piY\to Y$, and that this counit be a
cokernel of the displayed composite. These are universal properties for
all maps in the product category. They allow the extension to be nonsplit.

`RankOneJacquetPairStatement` asserts these properties for the indicated
functors and all such $b$, along with additivity of $p$ and $i$ and
monicity of the unit of $a$. Existence and normalization of $b$ are
separate. The statement specializes the corresponding hypotheses of
`Langlands.CategoryTheory.RankOneBoundaryStatement`. It is motivated by
the total length estimate in `RationalRankOneJacquetBoundStatement`
and the natural vanishing in `LeviOppositionVanishingStatement`.

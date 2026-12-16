# Congruence in symmetric trace coordinates

Let $B$ be a finite-dimensional simple rational algebra with involution
$\sigma$, and let $c$ be a basis of its symmetric subspace. Over a
commutative topological rational algebra $R$, give $D=R\otimes_{\mathbb Q} B$
the module topology and assume it is a topological ring. Denote by $L$
the coordinate map `traceLevelLinear` and by $S$ the reconstruction
`traceLevelLift` for $c$.

`FrameAxis.traceTwist` is the additive homeomorphism $LTS$, where $T$
is `FrameAxis.twistLevel` on $D$ for the chosen axis and unit. The
identity $LS=1$ holds on tuples, and $SL$ fixes symmetric elements by
`traceLevelLift_of_symmetric`. Since $S$ has symmetric image and $T$
commutes with the involution, the inverse is obtained using the inverse
unit. Continuity follows from continuity of module maps and multiplication.
The two intertwining lemmas give $S(LTS)=TS$ and $(LTS)L=LT$ on
symmetric arguments of the latter identity.

Suppose $R$ is second countable and Hausdorff with Borel measurable
space and $D$ is Hausdorff. For a compact open lattice $I$ satisfying
both frame congruence conditions and the complementary twist hypothesis,
`measurePreserving_traceTwist` proves invariance of any additive Haar
measure on tuples. Indeed $S^{-1}(I)$ is open, contains zero and equals
the image by $L$ of the closed symmetric part of $I$, so it is compact.
Invariance of this set follows from `IsComplementFrameTwist.level_mem_iff`.
Apply `measurePreserving_of_bijOn_compactOpen`.

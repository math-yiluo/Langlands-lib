# Smooth interpolation over a formal disc

`SmallerIdealLiftingStatement` is a variant of the adic lifting property for formally smooth algebras. For an $R$-algebra $A$ complete and separated for the $J$-adic topology, take a finitely generated ideal $I\subseteq J$. If $S$ is formally smooth over $R$, every $R$-algebra homomorphism $S\to A/I$ lifts to $S\to A$.

`DiscInterpolationStatement` includes this assertion and applies it to a pair of sections over the disc. Let $K$ be a field, $S$ formally smooth over $K[[t]]$ and $B$ a Noetherian $K$-algebra. Suppose $p,q:B\to K$ are $K$-points separated by $b\in B$ with $p(b)=0$ and $q(b)=1$. Fix a family $z:S\to B$ over the closed point $t=0$. Prescribe sections $x,y:S\to K[[t]]$ reducing to $p\circ z$ and $q\circ z$ respectively. There exists a $K[[t]]$-algebra map

$$f:S\longrightarrow B[[t]]$$

reducing to $z$ and specializing coefficientwise at $p,q$ to $x,y$ respectively.

This construction uses the kernel of simultaneous reduction and evaluation as the smaller ideal. Its intended use is to produce families of positive loops with prescribed endpoints in the study of connected components of local Picard groups.

# Proof of descent and compatibility with pushout

The proof of `torusDescent` implements the quotient argument of Kaletha, arXiv:2209.14357v2, Construction 2.7.1, pp. 37–38, and the pushout of Remark 2.7.2.

Change the kernel of $D$ along $p$ and call the new middle group $C$. By `coverSquare` the two auxiliary maps extend to $f:C\to Y$ and $j:C\to X$, and the coordinates given by $f$ and the projection to $R$ identify $C$ with $Y\times_S R$. Now $f$ is an open quotient. Indeed, a rectangle $I\times J$ cut down to the pullback projects to $I\cap \pi_Y^{-1}(q(J))$. These rectangles give a basis and $q$ is an open surjection.

Take $x\in\ker f$ over $z\in R$. Then $q(z)=1$. Choose a lift of $z$ in $A$ with common kernel value $k$ under $a$ and $b$. In $C$, multiplying its image by the inverse of $k$ gives exactly $x$, by both pullback coordinates. Thus $j(x)=1$. `liftOfSurjective` descends $j$ through $f$, and the quotient topology gives continuity. The descended homomorphism respects both outer maps, so `cartesian_of_over` identifies its source with the pullback. Any other such lift gives the same $j$ by uniqueness in `coverSquare`, and $f$ is surjective.

For `pushLiftAt`, compose the original lift with the map to the target pushout. `compactPushoutAt` gives exactness, centrality and the map on kernels. Applying `coverSquare` to this composite yields the required unique map on pushouts.

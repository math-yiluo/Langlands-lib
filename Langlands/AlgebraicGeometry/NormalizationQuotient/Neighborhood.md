# An affine chart containing the support over a neighborhood

Let $y:Y\to S$ be projective in the sense of `StacksIsProjective` and let
$i:X\to Y$ have finite composite $p=yi$. For each $s\in S$,
`affine_neighborhood` constructs affine opens $U\ni s$ and $V\subseteq y^{-1}U$
with $i^{-1}V=p^{-1}U$. This is the local chart needed to compute a direct
image from a finite support.

Start with an affine neighborhood $U_0$ of $s$. Over $U_0$, the projectivity
comparison in `LocallyProjectiveHProjective.Sym` gives a closed immersion into
relative projective space. The projection of that space to projective space
over the integers is affine, being a base change of the map from $U_0$ to
the terminal scheme. The integral model here is projective space over the
universe lift of the integers. Using `projectiveSpaceTwistOneAmple` and
`Picard.exists_isAffineOpen_of_finite_of_ample`, choose an affine open of
this model containing the image of the finite set $i(p^{-1}\{s\})$.
Its inverse image gives an affine $V_0\subseteq y^{-1}U_0$ containing that set.

The closed image $p(X\setminus i^{-1}V_0)$ misses $s$. Take a principal
neighborhood $U$ of $s$ in $U_0$ avoiding this image. Then
$V=V_0\cap y^{-1}U$ is principal in $V_0$ by `Scheme.basicOpen_appLE`,
and its inverse image in $X$ is exactly $p^{-1}U$.

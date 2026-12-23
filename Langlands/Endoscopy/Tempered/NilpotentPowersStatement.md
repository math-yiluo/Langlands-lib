# Nilpotent powers and a complementary matrix

`Langlands.Endoscopy.Tempered.NilpotentPowersStatement` is a linear algebra
ingredient for the regular orbit comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. The extra direction is intended for the Pfaffian
differential in even orthogonal type.

Let $X$ be a finite square matrix over a field $K$, with $X^{n+1}=0$
and $X^n\ne 0$. Then $\operatorname{rank} X\ge n$, and
$I,X,\ldots,X^n$ are linearly independent over $K$.
If $n=2m$ and $Z$ is a nonzero matrix with $ZX=cI$ for some $c\in K$,
then $Z$ together with the $m$ odd powers $X^{2i+1}$ for $0\le i<m$
forms a linearly independent family. This last assertion includes $m=0$.

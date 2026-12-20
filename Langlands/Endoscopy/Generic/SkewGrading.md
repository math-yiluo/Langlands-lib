# A grading for a skew nilpotent matrix

`SkewGradingStatement` supplies linear algebra for the nilpotent orbit and
local character expansion arguments of AGIKMS (arXiv:2410.13504v3,
Appendix D.3, pp. 183–184). It comes from the action of a skew
$\mathfrak{sl}_2$ triple on the defining space and on its Lie algebra.

Over a field of characteristic zero let $b$ be an invertible symmetric
or alternating matrix. Call a matrix $z$ skew if $z^t b+bz=0$.
For each skew nilpotent $x$ there is a skew $h$ with $[h,x]=2x$.
Its integral eigenspaces $W_i=\ker(h-i)$ are independent and span the
defining space. One has $xW_i\subseteq W_{i+2}$, and $u^t b v=0$ for
$u\in W_i$, $v\in W_j$ whenever $i+j\ne0$.

For this same $h$ and every positive integer $j$, each skew $z$ with
$[h,z]=jz$ has a skew preimage $y$ satisfying
$$[h,y]=(j-2)y,\qquad [x,y]=z.$$

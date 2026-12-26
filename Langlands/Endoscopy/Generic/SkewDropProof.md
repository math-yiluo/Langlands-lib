# Strictness of the orthogonal weight count

The theorem `Langlands.Endoscopy.Generic.skewDrop` proves
`SkewDropStatement`: for an invertible symmetric matrix $b$ over a field of
characteristic zero, with $V$ the space of matrices $y$ satisfying
$y^t b+by=0$, and $x\in V$ with $x^k=0$ and $k+1<d$ (where $d$ is the size
of the index set), the commutator $y\mapsto xy-yx$ on $V$ has kernel of
dimension strictly greater than $d/2$. The argument examines when the count
of ordered weight pairs behind `SkewRankStatement` could be an equality.

## A string-length obstruction

Write $E$ for the endomorphism of $F^d$ given by $x$ (through
`Matrix.toLinAlgEquiv'`). The private lemma `SkewDrop.obstruction` shows
that $\dim\ker E\le 2$ and $\dim(\ker E\cap\operatorname{im}E)\le 1$ cannot
both hold. Rank-nullity gives $d\le\dim\operatorname{im}E^r+r+1$ for every
$r$, by induction: the step from $E^0$ to $E^1$ loses at most two
dimensions, and each later step loses at most one, since it restricts $E$ to
$\operatorname{im}E^r\subseteq\operatorname{im}E$, where its kernel lies in
$\ker E\cap\operatorname{im}E$. Taking $r=k$, where $E^k=0$, gives
$d\le k+1$, contrary to the hypothesis. In particular $\dim\ker E>1$, since
otherwise both bounds would hold.

## Weights of an $\mathfrak{sl}_2$-triple

Since $x$ is nilpotent, `skewTriple` (applied to the matrix algebra with
transpose as involution and the trace pairing) completes $x$ to a triple
$(x,h,f)$ in $V$ with $[x,f]=h$, $[h,x]=2x$, $[h,f]=-2f$. Write $d_j$ for
the dimension of the eigenspace of $h$ for the eigenvalue $j$ on $F^d$.
Then `sl2Kernel` gives $\dim\ker E=d_0+d_1$.

The private lemma `SkewDrop.positive` shows
$\dim(\ker E\cap\operatorname{im}E)\le d_1+d_2$. Let $B_j$ be the sum of the
eigenspaces for the integers $j,j+1,j+2,\dots$. By
`Sl2Weights.ker_inf_range_le` the intersection lies in $B_1$, and by
`sl2Weights` the map $E$ sends $B_1$ onto $B_3$. Independence of the
eigenspaces gives $\dim B_1=d_1+d_2+\dim B_3$, so the kernel of $E$ on
$B_1$ has dimension $d_1+d_2$, and it contains the intersection.

## Counting ordered pairs

`SkewRank.weights` (with $\varepsilon=1$) supplies a weight function $w$ on
the indices such that every index has an index of opposite weight, two
distinct indices have weight $0$ or $1$, for every $j$ there are $d_j$
distinct indices of weight $j$, and the number of ordered pairs $(i,j)$
satisfying `WeightPairs.Good 1 w` is at most twice the kernel dimension of
the commutator on $V$. This predicate asks that $w(i)+w(j)\in\{0,1\}$ and
that $i\ne j$ or $1=-1$; the proof uses only pairs with $i\ne j$.

The private lemma `SkewDrop.strict` shows that there are strictly more
than $d$ such pairs. Projection to the first index is surjective by
`WeightPairs.surj`. Suppose it is injective, so each index has at most one
partner. Three distinct indices of weight zero would give one of them two
partners. Two distinct indices of the same positive weight $j$ would both be
partners of an index of weight $-j$. Thus $d_0\le 2$ and $d_j\le 1$ for
$j>0$. If $d_1>0$, then $d_0+d_1>1$ forces $d_0>0$, and an index of weight
one would be paired with an index of weight zero and with an index of weight
minus one, which are different. Hence $d_1=0$, so $\dim\ker E=d_0\le 2$ and
$\dim(\ker E\cap\operatorname{im}E)\le d_2\le 1$, which the obstruction
rules out. The projection is therefore surjective and not injective, so the
number of pairs exceeds $d$, and $d<2\dim\ker$ follows.

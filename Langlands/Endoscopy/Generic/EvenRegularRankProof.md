# Evaluation on a nilpotent string of codimension one

`evenRegularRank` proves `EvenRegularRankStatement`. Write $b$ for the Gram
matrix `EvenOrthogonal.gram m d` of size $N=2m+2$; it is symmetric
(`EvenLowerRank.gram_symm`) and, in characteristic zero, invertible
(`EvenLowerRank.gram_unit`). Call a matrix $X$ $b$-skew if
$X^tb+bX=0$; the Lie algebra `EvenOrthogonal.lieSpace m d` consists of the
$b$-skew matrices. The private lemmas below hold for any symmetric
invertible $b$ over a field of characteristic zero, with rows and columns
indexed by a finite type. They use the string lemmas `NilpotentString.power`,
`NilpotentString.chain` and `NilpotentString.ker_bound` of
`UnitaryRegularRankProof`.

## Skew matrices with a large kernel

- `move_power`: if $X$ is $b$-skew, then $(X^k)^tb=b(-X)^k$. So odd powers
  of $X$ are $b$-skew and even powers are self-adjoint for $b$.
- `two_le`: a nonzero skew-symmetric matrix $A$ has rank at least two. Its
  diagonal vanishes because $2\ne0$. Choose $A_{ij}\ne0$. Column $j$ is
  nonzero, its $i$-th entry being $A_{ij}$. A relation
  $c\cdot(\text{column }j)=\text{column }i$ would give, in the $j$-th
  coordinate, $0=cA_{jj}=A_{ji}=-A_{ij}$. So columns $i$ and $j$ are
  independent.
- `zero_of_large_ker`: a $b$-skew $X$ whose kernel has dimension at least
  $N-1$ is zero. Otherwise $bX$ is nonzero, since $b$ is invertible, and
  skew-symmetric, since $b$ is symmetric. Then
  $2\le\operatorname{rank}(bX)\le\operatorname{rank}X$, contradicting
  rank–nullity.

## The nilpotence bound

`nil_bound`: a nilpotent $b$-skew $X$ of size $N=2m+2$ satisfies
$X^{2m+1}=0$. By `power`, $X^{2m+2}=0$. If $X^{2m+1}\ne0$, `chain` gives a
vector $v$ with $v,Xv,\dots,X^{2m+1}v$ independent. The $2m+1$ independent
vectors $Xv,\dots,X^{2m+1}v$ form the string of $Xv$, and $X^{2m+1}$
commutes with $X$ and kills $Xv$. By `ker_bound` the kernel of $X^{2m+1}$
has dimension at least $2m+1=N-1$. Since $X^{2m+1}$ is $b$-skew by
`move_power`, `zero_of_large_ker` gives $X^{2m+1}=0$, a contradiction.

## The upper bound on the centralizer

`orth`: if $X$ and $Y$ are $b$-skew and commute, then
$v^t(X^{2i})^tbYv=0$, that is, $X^{2i}v$ and $Yv$ are orthogonal for the
bilinear form of $b$, for every vector $v$ and every $i$. Indeed
$A=(X^{2i})^tbY$ is skew-symmetric: by `move_power` and the commutation,
$A^t=Y^tbX^{2i}=-bYX^{2i}=-bX^{2i}Y=-(X^{2i})^tbY$. Hence $v^tAv=0$.

`upper`: let $W$ be a subspace of $b$-skew matrices, of size $N=2m+2$, and
let $x\in W$ with $x^{2m+1}=0$ and $x^{2m}\ne0$. Then the centralizer of
$x$ in $W$, the kernel of $y\mapsto xy-yx$ on $W$, has dimension at most
$m+1$. Take $v$ from `chain` with $v,xv,\dots,x^{2m}v$ independent.
Evaluation at $v$ is injective on the centralizer: if a commuting $y$
kills $v$, then `ker_bound` gives it a kernel of dimension at least
$2m+1=N-1$, so $y=0$ by `zero_of_large_ker`. By `orth` the image of the
evaluation lies in the $b$-orthogonal of the span of the vectors $x^{2i}v$
for $0\le i\le m$. These $m+1$ vectors are independent, being part of the
string, and $b$ is nondegenerate, so this orthogonal has dimension
$N-(m+1)=m+1$.

## The main theorem

Let $x$ be a nilpotent element of `lieSpace m d`; its index type has
$2m+2$ elements. Then `nil_bound` gives $x^{2m+1}=0$. If the rank of the
commutator map is $2m(m+1)$, then $x^{2m}\ne0$, since otherwise
`evenLowerRank` makes the rank strictly smaller.

Conversely let $x^{2m}\ne0$, and let $c$ be the dimension of the
centralizer of $x$ in the Lie algebra. Then `upper` gives $c\le m+1$. As
$x^{2m+1}=0$ with $2m+1<2m+2$, `SplitLowerRank.large_kernel` shows that the
kernel of $x$ has dimension at least two, so `skewRank` applies and gives
$2m+2\le2c$. Thus $c=m+1$. Rank–nullity with the dimension
$(m+1)(2m+1)$ of the Lie algebra (`EvenLowerRank.dimension`) gives the
rank $(m+1)(2m+1)-(m+1)=2m(m+1)$.

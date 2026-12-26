# From a full nilpotent string to the regular unitary rank

`unitaryRegularRank` proves `UnitaryRegularRankStatement`. The notation is
that of `UnitaryLowerRankProof`: $E=F[\tau]/(\tau^2-a)$ is the algebra
`TraceCartan.Extension a` with conjugation $\tau\mapsto-\tau$, $J$ is the
signed antidiagonal $n$ by $n$ matrix, $Y^*=\overline Y^t$, and
$V=\{Y\in M_n(E):Y^*J+JY=0\}$ is the $F$-subspace
`UnitaryRegular.lieSpace a n`. For $x\in V$ write $\operatorname{ad}x$ for
$Y\mapsto xY-Yx$.

## Nilpotent strings

The namespace `Langlands.Endoscopy.Generic.NilpotentString` records the
following facts about a square matrix $X$ over an arbitrary field, indexed
by a finite type with $N$ elements. They are public for reuse; the even
orthogonal argument in `EvenRegularRankProof` uses them.

- `power`: a nilpotent $X$ satisfies $X^N=0$. Its characteristic
  polynomial is $t^N$ (`Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent`),
  and the Cayley–Hamilton theorem applies.
- `chain`: if $X^d=0$ and $X^{d-1}\ne0$, some vector $v$ has
  $v,Xv,\dots,X^{d-1}v$ linearly independent. Take $v$ with
  $X^{d-1}v\ne0$; a standard basis vector serves. Given a vanishing
  combination $\sum_i c_iX^iv=0$, the coefficient $c_j$ vanishes by strong
  induction on $j$: applying $X^{d-1-j}$ kills the terms with $i>j$, the
  terms with $i<j$ vanish by induction, and what remains is
  $c_jX^{d-1}v=0$.
- `eval v` is the linear map $A\mapsto Av$ from matrices to vectors.
- `ker_bound`: if $X^iv$ for $i<d$ are independent and $Y$ commutes with
  $X$ and kills $v$, then $Y$ kills every $X^iv$, so its kernel has
  dimension at least $d$.
- `full`: if $X$ is nilpotent and $X^{N-1}\ne0$, the centralizer of $X$ in
  the full matrix algebra, that is, the kernel of $Y\mapsto XY-YX$, has
  dimension $N$. Take $v$ from `chain` with $d=N$, using `power`.
  Evaluation at $v$ is injective on the centralizer: a commuting $Y$ with
  $Yv=0$ has a kernel of dimension $N$ by `ker_bound`, so $Y=0$. This
  bounds the dimension by $N$. Conversely $1,X,\dots,X^{N-1}$ lie in the
  centralizer and their evaluations at $v$ are independent, so they are
  independent.

## From rational to full centralizers

The private map `combine` and lemma `inj` repeat the injection of
`UnitaryLowerRankProof`: for an $F$-subspace $S\subseteq V$, the
$F$-linear map $(u,v)\mapsto u+\tau v$ from $S\times S$ to $M_n(E)$ is
injective. If $u=-\tau v$, then $u^*=\tau v^*$ since
$\overline\tau=-\tau$. The skew equations $u^*J=-Ju$ and $v^*J=-Jv$ then
give $2\tau Jv=0$, so $v=0$ because $2$, $\tau$ and $J$ are invertible, and
$u=0$.

`UnitaryRegularRank.ker_le` applies this to the rational centralizer
$S=\ker(\operatorname{ad}x|_V)$. Both $S$ and $\tau S$ lie in the full
centralizer $R=\ker(\operatorname{ad}x)\subseteq M_n(E)$, which is an
$E$-subspace because $\operatorname{ad}x$ is $E$-linear on $M_n(E)$. Hence
$2\dim_FS\le\dim_FR=2\dim_ER$, that is, $\dim_FS\le\dim_ER$.

## The main theorem

Let $n>0$ and let $x\in V$ be nilpotent. If the rational rank of
$\operatorname{ad}x|_V$ is $n(n-1)$, then $x^{n-1}\ne0$, since otherwise
`unitaryLowerRank` makes the rank strictly smaller than $n(n-1)$.

Conversely let $x^{n-1}\ne0$. By `full` over $E$, $\dim_ER=n$, so
rank–nullity on $M_n(E)$ gives $\dim_E[x,M_n(E)]=n^2-n$, and
`UnitaryLowerRank.rank_le` bounds the rational rank by this number. On the
other side, `ker_le` gives $\dim_F\ker(\operatorname{ad}x|_V)\le n$, and
rank–nullity with $\dim_FV=n^2$ (`UnitaryLowerRank.dimension`) makes the
rational rank at least $n^2-n$. Hence the rational rank is $n(n-1)$.

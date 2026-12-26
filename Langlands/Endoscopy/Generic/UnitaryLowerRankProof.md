# Comparing the rational and full matrix commutator images

`unitaryLowerRank` proves `UnitaryLowerRankStatement`. Let $F$ be a
field, $a\in F^\times$ a nonsquare, $E=F[\tau]/(\tau^2-a)$ the algebra
`TraceCartan.Extension a` with conjugation $\tau\mapsto-\tau$, and $J$
the signed antidiagonal $n$ by $n$ matrix. Write $Y^*=\overline Y^t$ and
$V=\{Y\in M_n(E):Y^*J+JY=0\}$, the space `UnitaryRegular.lieSpace a n`.

## Public lemmas

The namespace `Langlands.Endoscopy.Generic.UnitaryLowerRank` provides
the following for other unitary arguments.

- `Mat a n` is $M_n(E)$ and `J a n` is the signed antidiagonal matrix
  over $E$.
- `sigma a n` is $Y\mapsto Y^*$ as an $F$-linear map; it is $F$-linear
  because the conjugation fixes $F$.
- `trace a n` is the $F$-linear map taking the constant coefficient
  (the coefficient of $1$ in the basis $1,\tau$) of the matrix trace.
- `trace_separates`: if `trace a n (x * y) = 0` for all $y$, then $x=0$.
  A nonzero value of $\operatorname{tr}(xy)\in E$ can be scaled to one
  by replacing $y$ with an $E$-multiple, whose constant coefficient is
  then $1\neq0$. So all traces $\operatorname{tr}(xy)$ vanish, and
  $x=0$ by nondegeneracy of the matrix trace pairing.
- `gram_unit`: $J$ is invertible.
- `gram_sign`: $J^*=J$ or $J^*=-J$. Indeed $J^*=J^t$ since the entries
  lie in $\{0,1,-1\}$; then $JJ^t=1$ and $J^2=(-1)^{n-1}$ give
  $J^t=\pm J$.
- `triple` (characteristic zero): every nilpotent $x\in V$ has
  $h,f\in V$ with $f$ nilpotent, $xf-fx=h$, $hx-xh=2x$ and
  $hf-fh=-2f$. This is `skewTriple` for the algebra $M_n(E)$ over $F$
  with $b=J$, the involution `sigma`, which reverses products, and the
  functional `trace`. The latter is symmetric by cyclicity of the
  matrix trace and vanishes on nilpotents because nilpotent matrices
  have trace zero.
- `dimension` (characteristic zero): $\dim_F V=n^2$.
- `rank_le` (characteristic zero): for $x\in V$, the $F$-dimension of
  the image of $Y\mapsto xY-Yx$ on $V$ is at most the $E$-dimension of
  the image of the same map on all of $M_n(E)$.

## The injection behind `dimension` and `rank_le`

For an $F$-subspace $S\subseteq V$, the $F$-linear map
$(u,v)\mapsto u+\tau v$ from $S\times S$ to $M_n(E)$ is injective. If
$u=-\tau v$, then $u^*=\tau v^*$ since $\overline\tau=-\tau$. The skew
equations $u^*J=-Ju$ and $v^*J=-Jv$ then give $2\tau Jv=0$, so $v=0$
because $2$, $\tau$ and $J$ are invertible, and $u=0$.

With $S=V$ the injection gives $2\dim_F V\le\dim_F M_n(E)=2n^2$. The
reverse inequality $n^2\le\dim_F V$ is the unitary part of
`Tempered.lieDimension`, so `dimension` follows.

For `rank_le` take $S=[x,V]$. The skew equation is closed under
commutators, so $S\subseteq V$. Both $S$ and $\tau S$ lie in the full
image $R=[x,M_n(E)]$, which is an $E$-subspace because the full
commutator map is $E$-linear. The injection then gives
$2\dim_F S\le\dim_F R=2\dim_E R$.

## The main theorem

Let $n>0$ and $x\in V$ with $x^{n-1}=0$. Then $x$ is nilpotent, and
`triple` gives $h,f$ with the triple relations. These relations also
hold with the scalar $2$ read in $E$, so `matrixLowerRank`, applied
over $E$ with $k=n-1<n$, bounds $\dim_E R$ strictly below $n(n-1)$.
Combined with `rank_le` this gives the statement.

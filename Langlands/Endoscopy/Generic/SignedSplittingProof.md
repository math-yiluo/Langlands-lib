# Proof of simultaneous splitting for the signed twist

`signedSplitting` proves `SignedSplittingStatement` from
`Langlands.Endoscopy.Generic.SignedSplitting`. It imports `signedTrace`
(module `SignedTraceProof`) and `signedShift` (module `SignedShiftProof`).

## The abstract splitting

The private lemma `SignedSplitting.decompose` works on any vector space $A$
over a field of characteristic zero, with an involution $S$ and an idempotent
$P$ commuting with $S$. Put $X=\ker(S-1)\cap\ker(P-1)$,
$Y=\ker(S-1)\cap\ker P$ and $T=\ker(S+1)$. The map
$i((x,y),t)=x+y+t$ is linear.

* It is injective. If $x+y+t=0$, applying $S$ gives $x+y-t=0$, so $2t=0$
  and $t=0$ because $2\ne0$. Applying $P$ to $x+y=0$ gives $x=0$, and
  then $y=0$.
* It is surjective. For a vector $a$ put $m=(a+Sa)/2$ and $t=(a-Sa)/2$.
  Then $Sm=m$ and $St=-t$. Since $P$ is idempotent and commutes with $S$,
  $Pm\in X$ and $m-Pm\in Y$, and $Pm+(m-Pm)+t=a$.

So $i$ is a linear equivalence. Since $P$ commutes with $S$ it preserves $T$,
and $q$ is the restriction of $P$ to $T$. The two coordinate formulas follow
by applying $S$ and $P$ to each summand: $S(x+y+t)=x+y-t$, and
$P(x+y+t)=x+0+q(t)$.

## Application to matrices

Take $A$ the $(n+1)\times(n+1)$ matrices over $L$, $S$ the signed adjoint and
$P$ the strict upper projection. `signedTrace` gives that $S$ is involutive
and commutes with transpose. `signedShift` gives that $P$ is idempotent and
commutes with $S$, and that $S$ sends the opposite unit shift $Z$ to $-Z$. So
$Z$ lies in $T$, and $z=Z$ satisfies $i(0,z)=Z$.

For the dimension bound, transpose preserves $\ker(S-1)$ because $S$ commutes
with transpose. It sends a strictly upper triangular matrix to a strictly
lower triangular one, which $P$ kills. Hence transpose maps $X$ into $Y$. It
is injective, so $\dim_K X\le\dim_K Y$ by
`LinearMap.finrank_le_finrank_of_injective`.

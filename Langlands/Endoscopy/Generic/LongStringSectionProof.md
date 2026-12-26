# An intertwiner and a correction on the kernel

The proof of `longStringSection` first bounds the rank of every $Y$ with
$Y^{n+1}=0$ by $n$. Sizes at most $n$ need nothing more. In size $n+1$
the kernel of $Y$ is nonzero because $Y$ is nilpotent. In size $n+2$ the
private lemma `large_kernel` applies: if the kernel of an endomorphism
has dimension at most one, each power lowers the rank by at most one, so
no power below the dimension vanishes. Since $n+1<n+2$, the kernel of $Y$
has dimension at least two.

By the private lemma `chain`, a vector $v$ with $X^nv\ne 0$ gives
independent vectors $v,Xv,\ldots,X^nv$: applying $X^{n-j}$ to a linear
relation isolates the coefficient of $X^jv$, and induction on $j$ kills
all coefficients. The last $n$ vectors lie in the image of $X$, so by the
rank bound they span it and $X$ has rank $n$. Choose $A$ taking $X^nv$ to
$v$ and killing the earlier vectors. For

$$S(Y)=\sum_{i=0}^n Y^{n-i}AX^i,$$

telescoping gives $YS(Y)=S(Y)X$ under the exponent bound. At $X$ the sum
fixes $v$ and commutes with $X$, hence fixes the entire string and the
image of $X$. In particular $B=1-S(X)$ satisfies $XB=BX=0$. Also
$XTX=X$ where $T$ is the corresponding sum at $X$ with $n$ replaced by
$n-1$. For $n=0$ the identity follows from $X=0$.

For $Y$ near $X$, the matrix $R=1+(Y-X)T$ is invertible. The equality
$RX=YTX$ puts the image of $RX$ inside the image of $Y$. Since $RX$ has
rank $n$, which bounds the rank of $Y$, the two images coincide. Thus
$YTR^{-1}$ fixes the image of $Y$, that is $Y(1-TR^{-1}Y)=0$. The matrix

$$P(Y)=S(Y)+(1-TR^{-1}Y)B$$

still intertwines, since multiplying the correction by $Y$ on the left or
by $X$ on the right gives zero. At $X$ the correction equals $B$, so the
limit is $S(X)+B=1$. The matrices carry the module topology
(`HarmonicAnalysis.isModuleTopology_matrix`), and the proof uses
`BaseChange.finiteAlgebra_exists_tendsto_unit` to take the inverse of $R$
near the base point.

# The terminal line and the Gram matrix of a weight string

The kernels of $X^i$ grow strictly up to $i=n$. Indeed stabilization at an
earlier step would persist until $n+1$, contradicting $X^n\ne0$. When
the ambient dimension is $n+2$, `SplitLowerRank.large_kernel` gives a
kernel of dimension at least two at the first step, which is available
since $n>0$. Thus in both dimensions rank-nullity bounds the rank of
$X^n$ by one.

The integral weight decomposition `sl2Weights` gives an $H$-eigenvector
$v$ of weight $k$ with $X^nv\ne0$, since otherwise the kernel of $X^n$
would contain every weight space. We claim $c=B(v,X^nv)\ne0$. Otherwise,
for any coordinate vector $w$, a nonzero $B(w,X^nv)$ would force $X^nw$
and $X^nv$ to be independent. Indeed skewness moves the power to the first
slot, and $B(X^nw,v)$ would be nonzero while $B(X^nv,v)=0$. This would
contradict the rank bound. The vanishing for all coordinate vectors would
give $bX^nv=0$, also impossible.

The raising relation gives $X^iv$ weight $k+2i$. Skewness of $H$ implies
that a nonzero $B(v,X^iv)$ requires $2k+2i=0$, because $\sigma$ fixes
integer scalars. This happens for $i=n$ and can happen for no other $i$.
Moving the power from the first slot to the second gives the asserted
signed antidiagonal.

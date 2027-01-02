# Averaging the discrepancy of two homomorphisms

Suppose $q:M\to W$ is onto a finite group, $t:A\to H$ embeds an abelian group, and the $|W|$-th power map on $A$ is bijective. For homomorphisms $u,v:M\to H$ agreeing on the kernel of $q$, suppose $v$ normalizes the image of $t$ and write
$$t(d(x))=u(x)v(x)^{-1}.$$
Pull back conjugation by $v(x)$ along $t$ to get an endomorphism $f_x$ of $A$. Then $d$ factors through $W$ and $d(xy)=d(x)f_x(d(y))$. Form $a$ by multiplying the discrepancies on representatives of all the elements of $W$. Reindexing by left translation gives $a=d(x)^{|W|}f_x(a)$. Its unique $|W|$-th root $b$ therefore satisfies $b=d(x)f_x(b)$. This proves `average`, with $u(x)=t(b)v(x)t(b)^{-1}$.

For `centralizer`, suppose also that $v(\ker q)$ centralizes $t(A)$ and every homomorphism from $A$ to $A$ invariant under the $f_x$ is trivial. Now $f_x$ depends only on $q(x)$. Multiplying all these endomorphisms pointwise gives an invariant homomorphism by reindexing by right translation. On fixed elements this is the $|W|$-th power, so the only fixed element is the identity.

In `twist` the two maps are $U_\delta$ and $\delta v$ for a group acting on $H$ and preserving $t(A)$. A conjugator in $t(A)$ is already unique from its effect on one representative of each element of $W$. Indeed, transport the quotient of two proposed conjugators by $\delta^{-1}$ and apply the centralizer result. The composition law for $U_\delta$ on the values of $v$ then gives the left cocycle law by uniqueness. Local constancy follows by imposing equality on the two finite tables of values at those representatives, and the correction is the identity whenever the two maps agree.

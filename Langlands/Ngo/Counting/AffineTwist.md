# Twisted points of an integral affine variety

Let $k$ be a finite field of order $q$, let $A$ be a finite type $k$-algebra which is a domain, and let $r$ be a $k$-algebra automorphism with $r^d=1$ for some $d>0$. Theorem `exists_arithmetic_twist` gives an integer $l>0$ and a point $x:A\to\Omega$ over $k$ in an algebraic closure such that
\[
x(r a)=x(a)^{q^l} \qquad (a\in A).
\]
For the chosen algebraic closure, `exists_geometric_twist` gives a point with $\sigma^l x=x\circ r$, where $\sigma$ is geometric Frobenius. Apply the arithmetic result to $r^{-1}$ and evaluate at $ra$, then use that $\sigma^l$ inverts the $q^l$ power map. These are auxiliary point existence results for Frobenius comparison over finite extensions as in Ngô §8.8.3.

To prove the arithmetic formula, take a minimal prime $P$ of $\Omega\otimes_k A$ preserved by $T=\operatorname{Frob}_q^n\otimes r$ for some $n>0$, using `exists_twisted_component`. The induced endomorphism `componentFrob` of $B=(\Omega\otimes_k A)/P$ is semilinear for the $q^n$ power map and locally periodic. Both assertions follow on representatives. Embed a field $K$ of order $q^n$ over $k$ in $\Omega$.

The lemma `PeriodicFrobenius.exists_point` applies to this endomorphism over $K$. Its fixed algebra is of finite type and becomes the domain $B$ over $\Omega$. By the affine Lang–Weil estimate it has a point over an extension of $K$ of degree $s=dm+1$. Lifting gives a point $y:B\to\Omega$ with $y(T^s b)=y(b)^{q^{ns}}$. Restrict along $a\mapsto [1\otimes a]$. Since $r^s=r$, the restricted point satisfies the desired equation with $l=ns$.

# Detection by evaluation on the residual group

`AubertLevi.term_subquotient` works in the unnormalized function model of a
Levi summand. Here $e:G\simeq\mathrm{GL}_n(E)\times H$ gives product coordinates,
$j(a)=e^{-1}(a,1)$, and $U\le P$ with $P$ normalizing $U$. The term is smooth
induction from $P$ of the ordinary $U$-coinvariants of $X$.

Given an embedding $i$ of $\rho$ into the GL restriction of this term, put
$f_b(w)=i(w)(e^{-1}(1,b))\in X_U$. Right translation gives
$$
f_b(\rho(a)w)=i(w)(e^{-1}(1,b)j(a))=i(w)(e^{-1}(a,b)).
$$
If every $f_b$ vanished, every function $i(w)$ would vanish everywhere,
contradicting injectivity for a nonzero source. For $j(a)\in P$, we can
also write $e^{-1}(a,b)=j(a)e^{-1}(1,b)$. Left covariance then gives
$f_b(\rho(a)w)=j(a)\cdot f_b(w)$ in the quotient action of $P$.
This proves `exists_evaluation`.

Suppose $\rho$ is irreducible supercuspidal and `BlockCondition` holds. If the
image of a conjugate $N$ of the radical of a proper standard block parabolic
lies in $U$, the quotient action is trivial on $j(N)$. Hence $f_b$ factors
through $\rho_N$ by `Jacquet.lift`. Supercuspidality makes $\rho_N$ zero,
contradicting the choice of $b$.
Thus the whole first factor lies in $P$. Evaluation now gives an injective GL
intertwiner by irreducibility, and the quotient map from $X$ to the coinvariants
is GL equivariant. Taking the range of the intertwiner and pulling back along
this surjection realizes $\rho$ as a subquotient of $X\circ j$.

The [normalized term proof](AubertLeviTermProof.md) applies this argument
after cancelling the two half-modulus twists.

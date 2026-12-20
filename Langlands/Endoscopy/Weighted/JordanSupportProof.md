# Proof of the support calculation along a twisted Jordan orbit

`jordanSupport` proves [`JordanSupportStatement`](JordanSupport.md), the
unit calculation for Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §§4.2 and 4.4, by computing in a bitorsor and its realization. Write $K$ for the compact open subgroup and
$U$ for the twisted unit. For any $\eta\in U$, the calculation
$U=K\eta$ identifies membership of $g\eta$ with membership of $g$ in $K$.
The right coset description of the same unit gives
$\alpha(K)\subseteq K$ for $\alpha=\operatorname{Ad}(\eta)$, since
$\eta k=\alpha(k)\eta$ belongs to $U$ for $k\in K$.

If $v^{p^n}\to1$ and $v^m\in K$ with $(m,p)=1$, openness gives
$v^{p^n}\in K$ for some $n$. Bézout's identity for $p^n$ and $m$ expresses
$v$ as a product of integral powers of these two elements of $K$.
This is `mem_of_pow`.

Suppose $\delta=u\eta=\eta u$ and $j(\eta)^b=1$ with $(b,p)=1$.
If $\delta\in U$ and $j(\delta)^a=i(k)$ with $k\in K$ and $(a,p)=1$,
then $i(k^b)=j(\delta)^{ab}=i(u^{ab})$ by commutation. The injectivity of
$i$ and `mem_of_pow` give $u\in K$. Translating $\delta$ by $u^{-1}$ gives
$\eta\in U$.

Now start with $\eta\in U$. Put $v=x^{-1}ux$ and $y=x^{-1}\alpha(x)$.
The conjugate $x^{-1}\delta x$ is $(vy)\eta$. If $vy\in K$, induction
using $\alpha(K)\subseteq K$ writes the $n$-th power of its image in the
overgroup as $i(k_n)j(\eta)^n$ with $k_n\in K$. At $n=b$ this equals
$i(v^b)$ by conjugating the identity $j(\delta)^b=i(u^b)$. Thus
$v^b\in K$, and `mem_of_pow` applies because conjugation is continuous.
It follows that $v\in K$ and then $y\in K$. The converse follows by
multiplication in $K$. Finally, if $x$ centralizes $\eta$, then $y=1$.
The indicator is one or zero according as $v$ belongs to $K$ or not.

# Divided derivatives and endoscopic transfer

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Definition C.2.1 and the proof of Proposition C.4.1](https://arxiv.org/abs/2410.13504v3) use derivatives normalized by the factorial of their order. This module proves the iteration calculation for the order-one diagram on p. 172. One may use spaces containing all successive ranks, with each derivative acting by an endomorphism that lowers rank. The actual representation spaces and diagram are inputs to such an application.

Let $T\colon X\times Y\to Z$ be complex bilinear and let $F,G,D$ be complex-linear endomorphisms of the respective spaces. `DividedTransfer.Compatible` means

$$D(T(x,y)) = T(Fx,y)+T(x,Gy).$$

To iterate, precompose a bilinear map in its first variable by $F$ or in its second by $G$. The two operators on bilinear maps commute. Induction on $n$ identifies $D^n(T(x,y))$ with the evaluation at $x,y$ of the $n$th power of their sum applied to $T$. The binomial theorem then gives `Compatible.iterate`, a sum over $i+j=n$ with coefficient $\binom{n}{i}$ on $T(F^ix,G^jy)$.

Write $F^{(a)}=F^a/a!$ and likewise for the other maps. If $F^{(a+1)}x=G^{(b+1)}y=0$, the ordinary powers also vanish above the respective bounds. At $n=a+b$ all pairs except $(a,b)$ drop out. Using $\binom{a+b}{a}a!b!=(a+b)!$ gives `Compatible.highest`,

$$D^{(a+b)}(T(x,y))=T(F^{(a)}x,G^{(b)}y).$$

The bounds need not be attained. In particular either order may be zero.

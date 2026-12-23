# Stationary phase for a regular orbital integral

Let $P$ be an [analytic kernel](Analysis.md) for $G$ over a characteristic-zero nonarchimedean local field $F$, with invariant pairing $B$ and character $\psi$. Fix regular semisimple $X,Y$ and let $\mathfrak t$ be the Lie centralizer of $Y$.

`StationaryPhaseStatement` asserts finiteness of
$$
S=\mathfrak t(F)\cap\operatorname{Ad}(G(F))X
$$
and gives a symmetric nondegenerate form on $V=\mathfrak g(F)/\mathfrak t(F)$ for each $Z\in S$. Writing bars for quotient classes, this form is
$$
q_Z(\bar H,\bar K)=B([H,Z],[Y,K]).
$$
The values of the family of forms outside $S$ are immaterial. There exists $R>0$, allowed to depend on the fixed pair and Fourier data, such that for all $a\in F$ with $|a|_F>R$,
$$
\widehat i_P(aX,Y)=\widehat i_P(X,aY)=
\sum_{Z\in S}\gamma\big(v\mapsto\psi(aq_Z(v,v)/2)\big)\,\psi(aB(Z,Y)).
$$
Here $\gamma$ is `Theta.weilIndex`. The sum counts distinct rational conjugates in the Cartan, with no further division by a Weyl order. If $S$ is empty, both kernel values vanish in this range.

This is the large-parameter formula of J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.1, p. 79, proposition and remark (1). The first argument is dilated there. The second argument is dilated in *Le lemme fondamental implique le transfert* (1997), §8.4, (1)–(2), p. 199. The two dilations give the same phase by bilinearity. In the normalized orbital formula the Jacobian for scalar dilation and the changes of the two half-discriminants cancel.

The coefficient $c_\psi(\mathfrak t)$ of the 1995 formula converts the exponential measure of I.6 to the self-dual measure of I.7, pp. 45–46. The coefficient in this statement already multiplies the self-dual Cartan measure of the 1997 paper, §1.1, pp. 153–154. In the exponential normalization of §4.4, p. 171, used in §§8.3–8.4, these measures agree. Allowing independent coherent Haar measures introduces the ratio of the torus scales at $Y$ and $X$, as in [the change formula](Change.md). When $S$ is nonempty the two centralizers are rationally conjugate, so this ratio is one. In the empty case rescaling preserves zero.

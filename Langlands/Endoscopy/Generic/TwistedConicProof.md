# Thickening fixed frequencies and killing the twisted trace

`twistedConic` proves `TwistedConicStatement`. It realizes a coset test on $Y$ as a test on $G$ through the twisted push and the chart $q$. Then `twistedTranslationTest` on $M\times Y$ detects nontrivial right translations, and `Tempered.ConicCharacter.integrated_zero` kills the integrated operator. The Fourier inversion step follows `Tempered.ConicTranslationProof`.

Write $\langle\cdot,\cdot\rangle_Y$ and $\langle\cdot,\cdot\rangle$ for the pairings $\psi\circ\beta$ and $\psi\circ B$. Let $T$ be the Fourier transform on $Y$ for $\psi$, $\beta$ and the Haar measure on $Y$, and let $\delta_s$ be `scalarDilation s`, so that $(\delta_s f)(y)=f(s^{-1}y)$.

## Choices made before the coset

Irreducibility makes the space of $\pi$ nontrivial; fix $v_0\ne0$. Smoothness of $\pi$, part of admissibility, gives an open subgroup $I$ of $G$ fixing $v_0$. Choose a compact open additive subgroup $W$ of $M\times Y$ inside the source of $e$ and inside $e^{-1}(I)$. Let $U$ be the neighborhood of zero in $M$ given by `twistedBox`, and choose a product neighborhood $O\times S$ of zero inside the source of $q$.

## Enlarging the frequency sets

Let $C\subseteq Y$ be compact and disjoint from $\{y:\chi(0,y)=\chi(0,0)\}$, and let $N\subseteq Y$ be a compact open additive subgroup. The private lemma `TwistedConic.thicken` treats the set $R_p$ of the powers $p^h$ together with zero, which is compact. For $s\in R_p$ and $y\in C$ one has $\chi(s\cdot0,y)\ne\chi(0,0)$. The tube lemma and a basis of compact open subgroups then give a compact open subgroup $J\subseteq M$ with the following property. Let $D$ be the image of $J\times R_p\times C$ under $(m,s,y)\mapsto(sm,y)$. Then $D$ is compact, it is disjoint from $\chi^{-1}(\chi(0))$, and it contains every $(p^hm,y)$ with $m\in J$ and $y\in C$. Consequently $p^h(x+N)\subseteq C$ implies $p^h((0,x)+J\times N)\subseteq D$.

## The product decomposition of the annihilator

Let $L$ be the annihilator of $J\times N$ in $M\times Y$, let $R$ be its projection to $M$ and let $K$ be the annihilator of $N$ in $Y$. The private lemma `TwistedConic.split` uses the hypothesis $B(z,(0,y))=\beta(z_2,y)$ and the symmetry of the pairings. They show that the second coordinate of every element of $L$ lies in $K$ and that $0\times K\subseteq L$. Subtracting $(0,y)$ then gives $L=R\times K$. The set $R$ is compact and open, since $L$ is and the projection is continuous and open. The set $K$ is compact.

## Large $n$

Apply `twistedTranslationTest` with the form $B$, the compact set $D$, the subgroups $J\times N$ and $W$, and the sequence $s_n=-a_n$. By `Tempered.MixedChart.shrink`, for large $n$ also $s_nR\subseteq U\cap O$. For large $n$ the set $s_nK$ also lies in the source of $f$, in $S$ and in $f^{-1}(V)$. Fix such an $n$, an exponent $l$ and a center $x$ with $p^l(x+N)\subseteq C$, and write $s=s_n$.

## Realizing the ambient test

Put $\varphi=\delta_s(T1_{x+N})$. By the private lemma `TwistedConic.formula`,
$$\varphi(y)=1_K(s^{-1}y)\,\langle s^{-1}y,x\rangle_Y\operatorname{vol}(N).$$
It is supported in $sK$, and `Tempered.GermDilation.transport` gives a test $b$ on $H$ with `InChart f φ b`.

Apply `twistedBox` to the nonempty compact open set $sR$. It gives a test $u$ of mass one and $c\ne0$ with two properties. Every point of the support of $P(u,b)$ has the form $g(m)\iota(t)\theta(g(m))^{-1}$ with $m\in sR$ and $t$ in the support of $b$. For $m\in sR$ and $t\in V$, the value of $P(u,b)$ at this point is $c\,b(t)$.

The private lemma `TwistedConic.chartBox` turns this into the following: $P(u,b)$ is supported in the target of $q$, and for $(m,y)$ in the source of $q$,
$$P(u,b)(q(m,y))=1_{sR}(m)\,c\,\varphi(y).$$
On $sR\times sK$ this follows from the formula for $q$ and from `InChart f φ b`. Elsewhere the support clause and injectivity of $q$ on its source give zero. Since $L=R\times K$ and $\langle s^{-1}(m,y),(0,x)\rangle=\langle s^{-1}y,x\rangle_Y$, this reads
$$P(u,b)(q(z))=1_L(s^{-1}z)\,\langle s^{-1}z,(0,x)\rangle\,c\operatorname{vol}(N).$$
This is the form required by `twistedTranslationTest` for the center $(0,x)$ and the dilation $s_n$.

## Passing back to the descent

For every $j\in G$, `twistedTranslationTest` gives $w\in W$ and $r\ne1$ with
$$P(u,b)(k\,je(w)j^{-1})=r\,P(u,b)(k)\quad(k\in G),$$
and $e(w)\in I$ fixes $v_0$. The orbit of $v_0$ spans the irreducible representation, so `Tempered.ConicCharacter.integrated_zero` makes the integrated action of $P(u,b)$ zero. Thus $\Theta(P(u,b))$ is the trace of the zero finite-rank endomorphism. By `twistedPush` with $a=1$ and the same test $b$, $P(u,b)-P(v,b)$ is a twisted conjugation difference, so $\Theta(P(v,b))=\Theta(P(u,b))=0$.

The extension identity gives $Q(T\varphi)=\Theta(P(v,b))=0$. By Fourier inversion and the scaling rule (the private lemma `TwistedConic.inverse`), $T\varphi=c'\,\delta_{a_n^{-1}}1_{x+N}$ with $c'\ne0$. The sign in $s=-a_n$ cancels the reflection in Fourier inversion. Hence
$$\operatorname{dilateDistribution}(a_n,Q)(1_{x+N})=Q(\delta_{a_n^{-1}}1_{x+N})=0.$$
The choice of $n$ preceded the choice of $l$ and $x$, as `Tempered.ConicVanishing` requires.

# Detecting the phase in twisted coordinates

`twistedTranslationTest` proves `TwistedTranslationStatement`. It adapts the phase calculation of `Tempered.ConicTranslationProof`: the test is given in the chart $q$, and the translations come from the chart $e$ through `MixedTranslation F q e`.

Write $\langle y,x\rangle=\psi(\beta(y,x))$. This pairing is a symmetric self-dual bicharacter, and $L$ is the annihilator of $M$; it is compact and open.

## Choices made before $n$

`Tempered.conicSeparation` gives a compact set $K\subseteq Y$ and a neighborhood $V$ of zero in $F$ with the following property. For every $h$ and $x$ with $p^h(x+M)\subseteq C$ there is an exponent $m$ with $p^mx\in K$ and $p^mL\subseteq L$. Moreover, for each $s\in V$ and $g\in G$ some $z\in L$ satisfies $g^{-1}(sz)\in W$ and $\langle z,p^mx\rangle\ne1$.

Let $K^\perp$ be the annihilator of $K$, an open subgroup. Apply `MixedTranslation F q e` to the compact set $L$ and the neighborhood $U=L\cap K^\perp$ of zero. This gives a neighborhood $D$ of one in $G$ and a neighborhood $B$ of zero in $F$.

## Large $n$

The set of powers $p^m$ together with zero is compact. By `Tempered.MixedChart.shrink`, for large $n$ every product $a_np^m$ lies in $V\cap B$, uniformly in $m$. By the same lemma, $a_nL$ lies in the source of $q$ and in $q^{-1}(D)$ for large $n$.

Fix such an $n$, an admissible pair $(h,x)$ with its exponent $m$, a scalar $d$ and the test $b$. On the target of $q$ one has $b(j)=\varphi(q^{-1}(j))$, where
$$\varphi(y)=1_L(a_n^{-1}y)\,\langle a_n^{-1}y,x\rangle\,d.$$
The test vanishes outside $D$. Indeed, if $b(j)\ne0$ then $j$ lies in the target of $q$ and $a_n^{-1}q^{-1}(j)\in L$, so $q^{-1}(j)\in a_nL$ and $j\in D$.

## The translation

Given $g$, put $s=a_np^m$ and choose $z$ as above. Set $w=g^{-1}(sz)\in W$, so that $gw=sz$. Both $w$ and $sz$ lie in the source of $e$, so equivariance gives $ge(w)g^{-1}=e(sz)$. Take $r=\langle z,p^mx\rangle\ne1$.

Suppose $j\in D$ or $je(sz)\in D$. The mixed estimate gives $u\in U$ with
$$q^{-1}(je(sz))=q^{-1}(j)+sz+su.$$
After division by $a_n$ the increment is $p^mz+p^mu$. It lies in $L$ because $z,u\in L$ and $p^mL\subseteq L$, so the indicator is unchanged. The private lemma `TwistedTranslation.phase` computes the phase by multiplicativity. The new factors are $\langle p^mz,x\rangle=\langle z,p^mx\rangle=r$ and $\langle p^mu,x\rangle=\langle u,p^mx\rangle=1$. The last value is one since $u\in K^\perp$, $p^mx\in K$ and the pairing is symmetric. Hence $b(je(sz))=rb(j)$.

If neither $j$ nor $je(sz)$ is in $D$, both sides vanish.

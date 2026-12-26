# The two-chart estimate for both endpoints

`twistedMixed` proves `TwistedMixedStatement`. The argument adapts the one-chart estimate of `Tempered.MixedChartProof` to a test chart $q$ and a translating chart $e$. The first four clauses of `MixedTranslation F q e` are hypotheses of the statement; the work is the uniform clause.

## The estimate near $(1,0)$

The private lemma `TwistedMixed.estimate` concerns pairs $(h,w)\in G\times Y$ near $(1,0)$. Write
$$E(v,w)=q^{-1}(q(v)e(w))-(v+w).$$
For $h$ in the target of $q$ put $v=q^{-1}(h)$ and compare $E$ at $(v,w)$ and at $(v,0)$. Since $e(0)=1$, the second value is zero. Strict derivative zero at $(0,0)$ gives, for every $c>0$,
$$\lVert E(v,w)-E(v,0)\rVert\le c\lVert(v,w)-(v,0)\rVert=c\lVert w\rVert$$
once both points are close to zero. Continuity of $q^{-1}$ at one makes this so for $(h,w)$ near $(1,0)$. Hence, near $(1,0)$, the vector $w$ lies in the source of $e$, both $h$ and $he(w)$ lie in the target of $q$, and
$$\lVert q^{-1}(h e(w))-(q^{-1}(h)+w)\rVert\le c\lVert w\rVert.$$

## Both endpoints

The private lemma `TwistedMixed.endpoints` intersects this neighborhood with its inverse image under the continuous map $(h,w)\mapsto(h e(w)^{-1},w)$, which fixes $(1,0)$. It then takes a product neighborhood $D\times B$ inside the intersection. For $w\in B$ the bound holds when $h\in D$. It also holds when $he(w)\in D$, by applying the second part of the intersection to $(he(w),w)$.

## Uniformity on a compact set

In `twistedMixed`, let $L$ be compact and $U$ a neighborhood of zero. Choose a ball of radius $r>0$ inside $U$, a bound $R$ for the norms on $L$ and $C=\max(R,0)+1$. Apply the two lemmas with $c=r/C$. By `Tempered.MixedChart.shrink`, the scalars $s$ with $sL\subseteq B$ form a neighborhood of zero in $F$. For a unit $s$ there and $z\in L$, put
$$u=s^{-1}\bigl(q^{-1}(he(sz))-(q^{-1}(h)+sz)\bigr).$$
Then $q^{-1}(he(sz))=q^{-1}(h)+sz+su$ and $\lVert u\rVert\le\lVert s\rVert^{-1}c\lVert s\rVert\lVert z\rVert<r$, so $u\in U$.

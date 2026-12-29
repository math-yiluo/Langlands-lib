# Bounding the relative different by an ideal of the base field

Fix a number field $F$, a finite set $S$ of its nonzero prime ideals and
a natural number $N$. The theorem `exists_discr_bound_of_ramification`
gives a uniform bound for the absolute discriminant of a Galois number
field $L/F$ of degree $n\le N$ whose ramification indices are one away
from $S$. The proof derives the bound from trace duality and prime ideal
factorization. In particular it also bounds the contribution of wildly
ramified primes.

Write $D$ for the relative different in $\mathcal O_L$. The key observation
is that for any nonzero ideal $I$ of $\mathcal O_F$,
$$
D\subseteq I\mathcal O_L\quad\Longrightarrow\quad n\in I.
$$
Indeed, `differentialIdeal_le_iff` gives integral trace on
$(I\mathcal O_L)^{-1}$. This inverse ideal contains the image of $I^{-1}$
by extension of fractional ideals. On elements $x$ of $I^{-1}$ the
trace is $nx$. Thus $n\in (I^{-1})^{-1}=I$.

Let $P$ lie over $\mathfrak p$ with ramification index $e$.
If $D\subseteq P^{ek}$, trace invariance under automorphisms gives the
same containment at every conjugate of $P$. Galois transitivity and the
equality of ramification indices put $D$ in the intersection of the
$ek$-th powers of all primes above $\mathfrak p$. These powers are
pairwise coprime, so their intersection equals their product
$\mathfrak p^k\mathcal O_L$. The observation gives $n\in\mathfrak p^k$.

For $\mathfrak p\in S$ take $k=v_{\mathfrak p}((N!))+1$.
Since $n$ divides $N!$, the conclusion $n\in\mathfrak p^k$ is impossible.
Thus $v_P(D)<ek$. For $\mathfrak p\notin S$, the ramification index one
criterion and `not_dvd_differentIdeal_iff` give $v_P(D)=0$. Combining
the containments using `Ideal.iInf_maxPowDividing_eq` yields
$$
I_0\mathcal O_L\subseteq D,\qquad I_0=(N!)\prod_{\mathfrak p\in S}\mathfrak p .
$$
Finally, the absolute norm of $D$ divides $\mathrm N(I_0)^n$.
The discriminant formula for a tower gives
$$
|\operatorname{disc}(L)|=\mathrm N(D)\,|\operatorname{disc}(F)|^n
\le \big(\mathrm N(I_0)\,|\operatorname{disc}(F)|\big)^N .
$$

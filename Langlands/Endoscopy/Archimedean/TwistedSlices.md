# Character expansion on twisted fixed point sets

`TwistedSlicesStatement` concerns a finite abelian group $R$ acting on a set $X$, a homomorphism $d:R\to R$, a character $c$ of $R$, and subsets $D_r$ of $X$ with $s+D_r\subseteq D_{r+d(s)}$. Fix a complex vector space $P$ of functions on $X$ closed under the action. A family of values $F_r$ on $D_r$ is `Compatible` if each $F_r$ separately extends to $P$ and
$$
c(s)F_{r+d(s)}(s+x)=F_r(x)\qquad(x\in D_r).
$$
The functions in Lean have values on all of $X$. Only their restrictions enter the hypotheses and conclusions.

There are functions $g_\beta\in P$, indexed by the complex characters of $R$, satisfying
$$
c(s)\beta(d(s))g_\beta(s+x)=g_\beta(x),\qquad
F_r(x)=\sum_\beta\beta(r)g_\beta(x)\quad (x\in D_r).
$$
The first identity holds for every $x\in X$. Moreover, if $H\le R$ and $x\in D_{r+h}$ for all $h\in H$, then for every character $\chi$ of $H$,
$$
\sum_{\beta|_H=\chi}\beta(r)g_\beta(x)
=\frac1{|H|}\sum_{h\in H}\chi(-h)F_{r+h}(x).
$$

This is the finite Fourier argument of Delorme–Mezo, *A twisted invariant Paley–Wiener theorem*, §8.3–4, Lemmas 14–15, pp. 369–373, adapted to the compact type comparison in Mœglin–Waldspurger, vol. 1, IV.3.4. In the fixed point setting, $D_r$ is the fixed set of $r\tau$ on the parameter space, $d(s)=s-\tau(s)$, and $c(s)=\chi_0(\tau(s))$. The character $\beta$ corresponds to the transformed minimal type in (8.4). For an elementary abelian group of exponent two, the coefficient condition then has the form of (8.5). Working with the total values on the fixed sets puts constituent values on the right of the last formula via character projection. Applying this identity to actual constituents requires identifying their values with those projections. Separate invariant Paley–Wiener extensions as in Lemma 9 and the realization of coefficients by tests as in §8.5 are additional analytic inputs.

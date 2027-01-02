# Translations in the norm of finite-order tests

`FiniteTestTranslationsStatement` gives the regularity of the translated
functions used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. II, IX.8.7 (9)–(11), printed pp. 1134–1135
(PDF pp. 574–575). The translation convention on printed p. 1132
(PDF p. 572) is $g_x(y)=g(y-x)$.

Fix any `FiniteTestSpace s a` with its uniform derivative norm through
order $a$. Let $g$ be a complex-valued $C^{a+m}$ function of compact
support on a real Euclidean space, and let $R\ge0$ bound the norms of
all its real Fréchet derivatives through order $a+m$, including its
values. Suppose $g_x$ has closed support in $s$ for each $x$ in an open
set $U$. Then the family of tests $f(x)$ representing $g_x$ on $U$ can
be chosen $C^m$ on $U$. For $x\in U$, $j\le m$ and directions $u$,
$$
 \|D^jf(x)\|\le R,\qquad
 \mathrm{eval}(D^jf(x)[u])(y)=D^j(z\mapsto g(y-z))(x)[u].
$$
Thus a first derivative in direction $v$ evaluates to $Dg(y-x)[-v]$.
The variable of differentiation in (10) here is the translation parameter.
No regularity or representation is required of $f$ outside $U$.
The result applies separately to the cutoff error and to the differentiated
fundamental solution occurring in (9), given their respective derivative
and support bounds.

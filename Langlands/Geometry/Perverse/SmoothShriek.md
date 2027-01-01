# The upper middle bound for smooth compact pushforward

Let $f:Y\to X$ be smooth of relative dimension $d$ between separated
schemes of finite type over a finite field of characteristic different
from $\ell$. For the middle perverse structure, `le_smoothShriek` gives

$$
K\in{}^pD^{\le n-d}(Y)\quad\Longrightarrow\quad
Rf_!K\in{}^pD^{\le n}(X).
$$

This follows by adjunction and middle Verdier duality. For a complex
$A$ of upper middle degree at most $-n-1$, `le_pull_smooth` bounds
$f^*A$ above by $-n-1+d$. By `middleDuality`, the dual $D_Y K$ has
lower middle degree at least $-n+d$. Thus every map from $f^*A$
to $D_Y K$ vanishes. The adjunction `pullPush` shows that
$Rf_*D_Y K$ has lower middle degree at least $-n$.
This adjunction argument is `ge_smoothPush`.

The dualizing complex pulls back by $f^!$ to the dualizing complex
of $Y$. With this identification, `isIso_verdierExchange` gives
$Rf_*D_Y K\simeq D_X Rf_!K$. Applying `middleDuality` again gives the
claimed upper bound.

In `le_lineShriek`, a pullback square presents $Y$ as the relative
affine line over $X$. Smoothness of relative dimension one is stable
under this base change. The case $d=1$ and $n=0$ therefore gives
nonpositive compact pushforward for upper middle degree at most $-1$.

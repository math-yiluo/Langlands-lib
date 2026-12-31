# From base conjugacy to regular lifts

`Langlands.Stabilization.Global.simpleRational` proves the
[rational conjugacy criterion](SimpleRational.md). For an element of the
image of $\rho$ choose the represented component $1$. Off the image,
surjectivity gives a contradiction or the second component works by its
coset condition.

The main step is `pull_regular`. Let $x$ be an auxiliary point and $q$ a
regular auxiliary point. Suppose their projections $X,Q$ satisfy
$g\rho(X)g^{-1}=\rho(Q)$. Coverage writes $g=\rho(a)d$ with $d$ represented
by an unweighted symmetry $c$. Faithfulness and triviality of the base twist
on rational points give

$$c.I(X)=a^{-1} Q a.$$

Lift $a$ to $b$ using surjectivity of the auxiliary projection. The twisted
conjugate $r$ of $q$ by $b$ is regular by transport of the regular model.
Its projection equals $c.I(X)$, so the strong regularity equivalences for
the projection and the chart isomorphism give regularity of $x$. Thus $x$
and $r$ are paired by $c$, and $r$ is geometrically conjugate to $q$.
The central translate in `Relates` can be chosen to be the identity. This
argument only uses the value of the top central character at the identity.

For two occurrences, use the same lower point in the two charts. The
auxiliary Levi projection formula and the base conjugacy hypothesis put
their ambient images in the situation of `pull_regular`. For a lower
symmetry, `pull_lower` takes the inverse base chart image and lifts it by
surjectivity. The lower regularity equivalences give a regular preimage.
Apply `pull_regular` to the two ambient images, using the base action
hypothesis. The lower multiplier is one, as required. The condition at
irrelevant restrictions follows from emptiness.

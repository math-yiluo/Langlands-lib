# Detecting a joint germ by products of local distributions

Arthur, *A stable trace formula III*, §3, pp. 39–40, (3.10)–(3.12′), evaluates Levi functions by products of local distributions. This module gives a linear algebra argument for extending that calculation to germ functionals on the product span. It complements the construction in [LeviMeasuredGerms](LeviMeasuredGerms.md).

Let $O_i$ be a finite family of orbital test spaces, $X_i$ their regular index sets and $L_i$ arbitrary filters on $X_i$. Write $D_i$ for `geometricAt` at $L_i$, the linear forms killing classes whose regular values vanish along $L_i$. The map `geometricValues` pairs the local quotient with $D_i$. Let $R$ be `regularSpanPi`, the span of the products of local regular values. For $f\in R$ let $T(f)$ be `distributionProduct` applied to these pairings. Thus on a pure product of the regular values of $x_i$ one has
$$
T(f)(d)=\prod_i d_i(x_i).
$$

`reconstruct` supplies one map $e:\prod_i X_i\to\prod_i D_i$ such that $T(f)\circ e$ and $f$ have the same germ at $\prod_i L_i$ for every $f\in R$. Take linear sections of the surjections from all scalar functions on $X_i$ to germs at $L_i$. Compose the local germ of regular values with the section and evaluate at $j_i$. This defines $e(j)_i\in D_i$ by `onQuotient`. For each pure product the section recovers each factor eventually. Finiteness gives simultaneous eventual equality in the product filter, and span induction gives the result for $f$.

It follows that $T(f)=0$ implies a zero joint germ. Conversely, each value $T(f)(d)$ factors through the joint germ by `measured_product` and linearity. `detect` proves this equivalence. `regular_mem` verifies membership in $R$ for `LeviEpsilon.regular` by induction on the generating Levi functions. None of these arguments requires finite dimension of the local germ spaces.

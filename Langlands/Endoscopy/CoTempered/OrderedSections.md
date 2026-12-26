# Packet induction in parabolic coordinates

`OrderedSectionsStatement` supplies a change of model for the connected
induction comparison in `OrderedConnected`. It relates the function
space and self-map of `Classification.ParabolicModel` to the normalized
induction functor used in the rational Aubert comparison. The construction
comes from the covariance and right translation formulas for smooth
induction.

Let $G$ be locally compact and nonarchimedean, $P=M\ltimes U$ a
semidirect decomposition in $G$ with $U$ closed, and $A$ a parabolic
model on a topological group $H$ with Levi coordinates in $L$. Fix
continuous group isomorphisms $e:G\to H$ and $m:M\to L$.
An `OrderedSections.Chart` specifies $k\in H$ with three properties.

* $\theta(x)=k e(x) k^{-1}$ carries $P$ onto the parabolic of $A$.
* The projection of $\theta(p)$ in $A$ equals $m$ applied to the
  Levi projection of $p$.
* The character `A.half` evaluated at $\theta(p)$ agrees with the
  positive half-modulus for $U$ evaluated at $p$.

Write $I$ for pullback by $m$ followed by normalized induction along
$P$. For every smooth complex representation $X$ of $L$, the conclusion
gives an equivalence $b_X$ from the packet induction pulled back by $e$
to $I(X)$. On functions it satisfies

$$
(b_X f)(x)=f(k e(x)).
$$

For a lift $w$ and a packet operator $T$, let $X_w$ be the pullback of
$X$ by the inverse Levi action of $w$. The operator gives a normalized
map $N$ into the induction of $X_w$ and an extension $a:X_w\simeq X$.
The same family of equivalences satisfies

$$
b_X(T.\mathrm{selfMap}\,f)=I(a)(b_{X_w}(N f)).
$$

Thus the extension in the packet operator is exactly the one carried
through the induction functor. The statement assumes the chart
equations and imposes no analytic normalization conditions on $N$.

# Restricting sections to a subscheme of length at most two

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), Lemma 4.7.2, pp. 64–65, treats restriction to the first
infinitesimal neighbourhood of a geometric point of the curve. Taking
$k$ algebraically closed and $R=\mathcal O_{X,x}/\mathfrak m_x^2$ gives
this case of `FirstJetStatement`. On a smooth curve at a rational point,
this algebra has dimension two over the field.

The assertion here allows a smooth proper geometrically connected curve
$X$ over any field $k$, a line bundle $D$ with $\deg D>2g(X)$ and a scheme
$C$ over $X$ satisfying `HasSplitPresentation D C`. Its coefficients are
locally free summands twisted by positive powers of $D$, with the untwisted
summands trivialized by a common finite étale surjection. For every closed
immersion $j:\operatorname{Spec} R\to X$ over $k$ with $R$ a finite
$k$-algebra of dimension at most two, every section of $C$ over $j$ extends
to a section over $X$. In the slice category the restriction is composition
with the map from `Over.mk j` to `Over.mk (𝟙 X.left)`.

The generalization uses the same degree estimate as the lemma. A finite
subscheme $Z$ of the smooth curve cuts out an effective divisor of degree
$\dim_k R$. For each weight $w$, the line bundle
$\omega_X(Z)\otimes D^{-w}$ has degree at most $2g-2+2-w\deg D<0$.
Its pullback still has negative degree on every geometric component of
the splitting cover. Thus the dual obstruction sections vanish after
pullback, and hence by faithful flatness already on the curve. This
explains the bound via Serre duality without dividing by the degree of
the cover. This module states the result.

# Height of a compact highest weight after projection

Fix a compact Cartan and an element $X_0$ positive on the chosen positive
roots, with height $h(\eta)=\operatorname{Im}\eta(X_0)$. For a linear
map $p:X\otimes F\to Y$ and a vector $x\in X$,
`HasProjectedHeightBound` means that some $p(x\otimes f)$ is a nonzero
compact highest vector whose weight has height at most the given bound.

For a connected group, `projectedHeightBound` supplies the bound
$h(\nu)+h(\mu)$ when $p$ intertwines both actions, $x$ is compact highest
of weight $\nu$, $p$ is nonzero on $x\otimes F$, and $F$ is finite
dimensional with a cyclic full highest weight vector of weight $\mu$.
Among weight vectors $f$ for which $p(x\otimes f)\ne 0$, maximize the
height of the weight $\eta$ of $f$. Such vectors exist by the Cartan
weight decomposition, and their heights come from the finite spectrum
of a single endomorphism. The positive compact root operators kill $x$
and raise the height on $F$, so they kill the projected tensor by
maximality. Its weight is $\nu+\eta$ and $h(\eta)\le h(\mu)$ by cyclicity.

The same maximization applied to the inclusion of a finite compact orbit
span proves `exists_compactHighest_in_subspace`. Every nonzero
compact-stable subspace contains a nonzero compact highest vector.

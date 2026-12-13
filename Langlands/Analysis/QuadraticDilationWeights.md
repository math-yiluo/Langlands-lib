# Quadratic weights and the vector field of the involution

For the compatible pair in `QuadraticDilationEstimateStatement`, put $Q(x)=B(x,x)$, $P(x)=B(Jx,x)$ and $Xf(x)=Df(x)[Jx]$. The smooth complex-valued functions `quad` and `quad (posForm B J)` represent these real quadratics after inclusion into $\mathbb C$. Differentiation along $x+vJx$ gives
$$
XQ=2P,\qquad XP=2Q,\qquad X(e^{iQ})=2iP e^{iQ}.
$$
Here the first identity uses symmetry and the second uses self-adjointness and $J^2=1$.

`Symbol J k w` means that $w$ and all its successive $X$ derivatives are smooth and each is bounded in norm by a constant times $(1+\|x\|)^k$. The finite order predicate `Reg` imposes this up to a specified number of derivatives. The product rule proves closure under products with addition of orders, using induction on the number of derivatives. Sums preserve a common order. The operator norm bound for the bilinear forms and the first two identities above give order two for both quadratics.

The key weight is $W=(1+P)^{-1}$. Strict positivity away from zero gives $P(x)\ge c\|x\|^2$ for some $c>0$ by compactness of the unit sphere and homogeneity. The compact lower bound also applies when the sphere is empty, with the origin handled separately. Thus $W$ is smooth and bounded by $2(1+c^{-1})(1+\|x\|)^{-2}$. The identity $XW=-2QW^2$ now proves `symbol_W` by induction. At each step the product rule uses the previous derivative bounds for the two factors $W$, giving order $2-2-2=-2$ again. This weight supplies decay under integration by parts without any singularity at the origin.

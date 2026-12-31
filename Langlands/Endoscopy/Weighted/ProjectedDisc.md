# Projecting a family disc to new coefficients

Let $X$ be a scheme over a field $k$ with formal coordinates at its
closed points, and let $H$ be a group scheme on $X$. At a closed point
$x$ put $K=\kappa(x)$ and $A=K\otimes_k\bar k$. Given a map $f:A\to B$
of $K$-algebras, `projectedDisc` and `projectedPuncture` are the disc and
puncture with coefficients $B$ mapped to $X_{\bar k}$ through the family
disc and puncture at $x$. The inclusion `projectedIncl` uses naturality
of restriction under $f$.

`projectedPositive` and `projectedLoops` identify sections of the pullback
of $H$ on these two schemes with positive loops and loops at $B$ of the
group on the original coordinate disc over $K$. To see this, the original
disc comparison `discIso` and puncture comparison `punctIso` give the
required equalities over $X$ after precomposition by the maps induced by
$f$. Apply `compareSections` to the identity isomorphisms on the common
underlying schemes. Naturality of the base change equivalences shows that
restriction corresponds to the positive loop map. `projectedLoops_integral`
therefore characterizes integral loops by extension to `projectedDisc`.

`projectedLoops_project` shows that restricting a puncture section along
`projectPuncture` amounts to applying the loop functor to $f$. This too
follows by projecting the sections back to $H$ over $X$ and comparing the
underlying maps.

Assume now $k$ perfect, $X$ smooth of relative dimension one and separated,
and $X_{\bar k}$ integral and topologically Noetherian. The map
`projectedBranch` to the geometric generic test is the composite through
`CurveFrame.branch`. For the pullback group locally of finite type over
$X_{\bar k}$, `projectedLoops_rational` computes a rational point on this
branch by applying the same loop functor map to the component at $x$ of
its principal adele in `CurveFrame.loops` coordinates.

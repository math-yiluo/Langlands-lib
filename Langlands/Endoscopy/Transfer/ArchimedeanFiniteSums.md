# Testing archimedean transfer by finite sums of orbital integrals

Fix one ordinary or twisted matching problem over an `RCLike` field with
the full-stabilizer measures of `Archimedean.Matches`. Assume the factor
transformation law and measure compatibility. Fix transversals on both sides.
For a smooth compactly supported source test $f$, write $a_\delta$ for its
transfer sum and $b_\delta(g)$ for the stable orbital integral of an
auxiliary test $g$. Both are **unnormalized** orbital expressions, so the
ratio of discriminant factors enters $a_\delta$ via `rawFactor`.

Assuming `OrbitalStatement` and `MatchingStatement`, `FiniteSumsStatement`
says that $f$ has a smooth match if and only if the following scalar test
holds.

Choose one compact set $K$ downstairs on $H(F)$ and real bounds $M(w,L)$
for every word $w$ of Lie algebra directions and compact set $L$ upstairs on
$J(F)$. These choices may depend on $f$. For every finite set of rows $s$,
complex coefficients $c_\delta$ and real number $r$ with
$$
 r < \operatorname{Re}\sum_{\delta\in s} c_\delta a_\delta,
$$
there must be a smooth auxiliary test $g$ with
$$
 r < \operatorname{Re}\sum_{\delta\in s} c_\delta b_\delta(g).
$$
Its support lies over $K$, and `WordBounds` requires
$|D_w g(x)|\le M(w,L)$ for $x\in L$, using the derivatives of left
translations from `ArchTest`, including the empty word. The central
character is the prescribed inverse character. The test may vary with
$s,c,r$. No equalities at the individual rows are required in this test.

The criterion comes from compactness on a fixed support stage and convex
separation in finite dimensions. Bounds on the next derivatives furnish
equicontinuity in local charts. The closed derivative coordinates of the
stage then permit compactness by Arzelà–Ascoli. Stable orbital evaluation is
continuous by absolute convergence and the stage topology. A missing point
in a finite projection can therefore be strictly separated by the real part
of a complex linear form. Compactness passes from all finite projections to
all rows at once. This is an internal criterion for existence. It does not
establish the required bounds for a particular transfer factor.

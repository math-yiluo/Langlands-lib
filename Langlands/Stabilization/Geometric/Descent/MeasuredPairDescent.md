# Measured Jordan products over one rational lift

Arthur, *A stable trace formula I. General expansions*, §2, pp. 27–28,
(2.4), gives ordinary descent for rational Jordan products. Its use in
*A stable trace formula II. Global descent formulas*, §1, pp. 12–13,
leads to (1.4) after central projection. `MeasuredOrbit.PairDescent`
expresses the raw input with an explicit change of orbital measure.
The ratios to the two bases use I, §1, (1.4), p. 19. Matching on regular
germs and the existence of the indicated measures are hypotheses here.

Fix a bounded representative with semisimple part $s$. For every rational
Jordan pair $b$ over $s$ meeting the prescribed levels, use its ambient
rational orbit $x$ whenever the orbital label is admissible. Equality of
triples records the component, the semisimple element and the pair. A pure
representative $y$ upstairs in the descendant must give the local class of
the unipotent factor of $b$. The measured ambient integral for $m$ is to be
$z$ times the descendant integral for $n$ on matched tests. For the raw
functions $f,g$ the required identity is

$$f(x,m)=i^G(S,s)\,|\operatorname{Stab}_S(b)|^{-1}\,g(y,n)/z.$$

The denominator uses the stabilizer of the pair. The scalar $z$ may vary
with the pair. Both ratios to basis vectors and the measure match refer to
the original bases.

`InvariantTerm.rematch_scaled` changes the pure representative and its
measure within the same orbital label. It uses the descendant raw source,
the unipotent projection statement, local finiteness and elliptic inputs.
If the former and new ratios are $r$ and $t$, equality of the raw products
changes the matching scalar to $z(r/t)$ and leaves the divided raw value
unchanged.

`MeasuredOrbit.comparison` applies this calculation to the indexed
unipotent lifts. The unipotent class theorem identifies the labels after
factoring the Jordan pair. The two rescalings fix regular orbital labels,
and assembly preserves the regular germ and the rescaled ambient orbital
form. Consequently `matchesMeasure` preserves $z$ through both changes
of coordinates. The ratio of each orbital integral to its basis vector
acquires the inverse coordinate scale. Under ambient admissibility,
hyperspecial levels and the indicated descendant projection hypotheses,
this gives `RawComparison` in the assembled basis for any chosen system
of unipotent ratios. The raw ordinary descent identity remains an input.

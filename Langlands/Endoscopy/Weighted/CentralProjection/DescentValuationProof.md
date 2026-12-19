# Transport of the positivity test

`descentValuation` proves [DescentValuationStatement](DescentValuation.md).
For an injective lattice map $f:X\to Y$ whose cokernel is killed by a
natural number $n$ prime to $p$, choose $g(y)$ with $f(g(y))=ny$.
Injectivity makes $g$ additive and gives $g(f(x))=nx$. By
[toralValuation](ToralValuationProof.md), $v(n)=1$, so division by $n$ is
available. Given $a:X\to E$, the evaluation $y\mapsto a(g(y))/n$ pulls
back to $a$. Two evaluations with the same pullback agree on $ny$ for
all $y$, hence agree everywhere.

Apply this to the two injections of
[IsogenyDenominatorProof](IsogenyDenominatorProof.md), using the
annihilators supplied by `isogenyDenominator`. For the central map first
identify a pair of evaluations with their sum on the product lattice.
The inverse restricts to the two factors. The two positivity equivalences
are then the corresponding clauses of `toralValuation`.

The proof uses a basis to compare the rank of a lattice with that of its
dual. Perfect duality identifies the ranks of characters and cocharacters.
Via `eM` and `eG`, the relevant ranks are bounded by that of $Y$ because
invariants are submodules. Via `eH`, the rank for $H$ is bounded by that
for $G$ because the coroot lattice is a submodule. An identification of
the character lattice for any further projection preserves rank as well.

Positivity of $m$ gives positivity on the quotient torus by `eM`. The
fixed differential reflects positivity, and `eG` is surjective, so $g$
is positive. Splitting at $G$ gives positivity on the center and on the
covering torus. Precompose the latter evaluation with `eH`, then apply
the central equivalence at both ends, including after each further
character identification.

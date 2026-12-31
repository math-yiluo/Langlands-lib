# Detecting local factors by a single test

The theorem `heckeFactorDetection` proves
[`HeckeFactorDetectionStatement`](HeckeFactorDetection.md). A single
symmetric test with nonzero action supplies a product test at every place
where the symmetric test space satisfies `Splits`.

## Finding the two slices

In `FactorDetection.detect`, let $R$ be a topologically irreducible unitary
action of a group identified with $X\times Y$ by the topological group
isomorphism $(a,b)\mapsto j(a)k(b)$. Write $p(a,b)$ for the pullback of
the continuous test. By uniqueness of Haar measure, `normalize` scales
the measure on $X$ so that the product measure pushes forward to the
specified Haar measure. Both factor measures are $\sigma$-finite.

Take a vector $v$ on which the integrated action of $p$ is nonzero.
`TestAction.integrable` gives Bochner integrability of the weighted orbit
of $v$. Applying Fubini in the two orders gives $x\in X$ and $y\in Y$
independently such that both
$$
\int_X p(a,y)R(j(a))R(k(y))v\,da,\qquad
\int_Y p(x,b)R(k(b))R(j(x))v\,db
$$
are nonzero. Here the factors commute. Each of the two scalar slices is
integrable. Indeed the corresponding vector integrand is integrable by
nonvanishing of its Bochner integral, and its norm is the absolute value of
the slice times a fixed positive vector norm. The slices are continuous.

The lemma `slice` uses `integratedIsometricAction` to integrate
$p(\cdot,y)$ against $R\circ j$ and $p(x,\cdot)$ against $R\circ k$.
The resulting bounded operators $A$ and $B$ are nonzero by the displayed
integrals, evaluated on $R(k(y))v$ and $R(j(x))v$ respectively.
Each commutes with every bounded operator commuting with the respective
factor action, by passage through the vector integral. In particular $A$
commutes with the complementary action and $B$ with the local action.

## Nonvanishing of the product

The lemma `nonzero_product` considers the closed subspace
$$
W=\bigcap_g\ker(A R(g)).
$$
It is invariant because $A R(g) R(t)=A R(gt)$, and proper because the
term at $g=1$ is $\ker A$. If $AB=0$, then for every $g=k(b)j(a)$,
$$
A R(g) B= R(k(b)) A B R(j(a))=0.
$$
Thus $W$ contains the nonzero range of $B$, contradicting irreducibility.
For any test given by $f(a,b)=p(a,y)p(x,b)$, Fubini integrates first in
$b$. Moving the bounded operator $R(j(a))$ and the scalar $p(a,y)$
through that integral gives $p(a,y)R(j(a))Bu$ on a vector $u$. Integration
in $a$ now gives $ABu$.

## The place decomposition and local factors

At a place $v$, `detect_place` takes $X=G(F_v)$ and $Y$ the kernel of
projection to $v$. Their images commute since at each place one image
has trivial component. The projection and its section give the product
isomorphism by `splitMulHomeomorph`. The two factors inherit second
countability and local compactness by closed embeddings.
Applying [`placeTests`](PlaceTestsProof.md) with the same test $p$ twice
puts the product of slices in the symmetric space. `HeckeData.multiplyAt_apply`
identifies its value in product coordinates.

For each label in `fixedLabels`, use the assumed nonzero test action
and unitarity together with irreducibility from the positive expansion.
`CoordinateData.finiteType` and the splitting at each selected place allow
the preceding argument. The inverse point isomorphism is surjective, so
the local action has the same image after passage to `atEmbedding`.
Both commutation properties therefore hold in these coordinates, giving
`Detected`. With local exhaustion, the second clause of the assumed
[`HeckeFactorOccurrenceStatement`](HeckeFactorOccurrence.md) gives
`SingleFactors`, a unitary local label and a nonzero intertwiner at each
selected place for each such global label.

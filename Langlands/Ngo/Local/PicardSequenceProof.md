# Interpolation in the normalized Picard kernel

`picardSequence` proves `PicardSequenceStatement`.

**The normalized Picard map.** The proof applies `discPicard_of_factorization`
to the Library theorems `cameralPicard`, `regularCentralizerComparison`,
`cameralComparison` and `cameralFactorization`, with the good characteristic
hypothesis, the adjoint, characteristic map and Kostant section data of the
comparison, and generic regularity of the parameter. The resulting
`DiscPicardResult` contains the normalized model of `HasNormalizedPicard`: a
smooth affine commutative group scheme $H$ over the disc and a map $f$ to it
from the local centralizer satisfying `PicardQuotient`, together with a
valuation $v$ onto $\mathbb Z^n$ satisfying `ValuationTopology`. By
`PicardQuotient`, the map $p$ of Picard groups induced by $f$ is continuous on
$K$-points for the geometric topologies of any presentations, and its kernel
has a `KernelPresentation` by a group scheme $Q$ over $K$ with affine
structure morphism. The `DiscPicardResult` also supplies a presentation of
the target by finite type stages, and `ValuationTopology` then gives an
isomorphism of topological groups from the target's $K$-points onto
$\mathbb Z^n$ with its discrete topology.

**First assertion.** A continuous homomorphism to $\mathbb Z^n$ sends the
connected component of the identity to $0$, since its image is preconnected.
If a positive power of a point lies in this component, the image of the
point is killed by a positive integer and is therefore $0$, as $\mathbb Z^n$
is torsion-free. So each $x_i$ lies in the kernel of $p$, that is, it is the
image of a point $y_i\in Q(K)$. Writing $Q$ as the spectrum of a $K$-algebra
$B$, the points $y_i$ are $K$-algebra maps $B\to K$; together they form one
$K$-algebra map $B\to\prod_{i\in\mathbb N}K$, hence a point
$y\in Q(\prod_i K)$ whose $i$-th coordinate is $y_i$. Naturality of the kernel
inclusion shows that the image of $y$ in the Picard group over the product
evaluates to $x_i$ at every index $i$.

**Second assertion.** Let $q$ be the left inverse of the lattice lift $l$
given by `SpringerComparison.IsComponentLift`, and put
$y_i = l(q(x_i))^{-1}x_i$. Then $q(y_i)=1=q(1)$, so the defining property of
$q$ gives a positive power of $y_i$ in the component of $1$. The first
assertion interpolates the $y_i$ by one point $z$ over the product, and
$x_i = l(j_i)\,y_i$ with $j_i=q(x_i)$.

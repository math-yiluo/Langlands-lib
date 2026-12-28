# Normalizing the change between two Levi matching charts

`SourceLevi.ChartComparison` constructs a change of auxiliary data for
one rational normalizer element \(n\) and two local matchings \(A,a\)
with a common Levi source. The motivation is the comparison in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.4.12, p. 97, using the auxiliary transitions of I.2.5–6,
pp. 35–40 and the automorphisms in I.3.2–4, pp. 59–63. The source scalar
for forward conjugation is \(t=\omega(n)^{-1}\), following I.2.1, p. 28
and [PairAction](PairAction.md) in the choice of inverse on p. 59.

## Construction

The input consists of aligned norm charts, a transition character,
its joint kernel condition, root and cycle comparisons on carried pairs,
volume comparisons on the stable side and the additional source volume
condition of [RowChange](NormalizerMatching.md). `change` constructs the
stable chart change. Choose the value of the multiplier \(w\) on one lift
so that \(\Delta_a(y)=w(x,y)t\Delta_A(x)\) for one carried pair if such a
pair exists. The ratio comparison of `TransitionCharacter.Compares` gives
the same identity on every carried pair by cancellation. Without any
carried pair one can choose an arbitrary origin and unit value. The joint
kernel and volume conditions yield the alignment of this transition.
`rows` therefore proves the `RowChange` criterion.

## Comparison of symmetries

For an old automorphism \(g\) fixing the source with scalar one, a `Square`
specifies compatibility with a new automorphism \(k\) in the kernel of its
Weyl projection. It requires the downstairs chart maps to commute around
the square and the products of characters along the two paths to agree
on the corresponding ordinary group fiber products.

Start with a matching pair \(x\) for \(A\), available from its automorphism
data. Move it by \(g\) to \(y\), then carry \(x,y\) across to \(r,s\) for
\(a\). The source entries of \(r,s\) agree. The kernel condition on \(k\)
provides a rational conjugator \(b\) and identifies its source scalar with
\(\omega_M(b)\). The image of \(r\) with the auxiliary entry of \(s\) thus
has factor \(\omega_M(b)\Delta_a(s)\) by rational conjugacy. Cancelling
this scalar and the two expressions for the factors gives the product
identity for the four multipliers on these matching pairs.

`Square.weights` extends this identity to all simultaneous lifts. The
displacements from the matching square lie in the four ordinary fiber
products, so the character identity accounts for all changes of multiplier.
Evaluating on lifts now proves `Square.tests`, the equality on auxiliary
test functions. If each old automorphism admits such a square, `respects`
proves the intertwining required by the Levi chart comparison. The choices
of new automorphisms need not define a group homomorphism.

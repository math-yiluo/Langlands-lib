# Dimension of the source of a change of model

Let $K$ be an algebraically closed field. Let $f:J\to H$ be a generically
invertible map of smooth affine group schemes over $K[[t]]$. Give their
framed torsor functors Picard laws, and let $p$ be a natural transformation
compatible with $f$ on loop classes. Use the field comparison between
framed torsors and loop cosets (`FieldCosetComparisonStatement`).

Suppose both functors have ind-scheme presentations, the target is constant
on integral domains, and the kernel of $p$ is represented by a group scheme
$Q$ as in `KernelPresentation`. Then `KernelPresentation.dim_eq` proves
that the source presentation has dimension $\dim Q$. The argument works
for any such presentations. It isolates the dimension comparison behind
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.7–3.8, pp. 47–49.
Representability of the kernel and constancy for a particular target are
separate hypotheses here.

## Passage to the kernel

Over an algebraically closed extension field each class has a loop
representative. Compatibility with $f$ on loops and the defining
multiplication identity of the two Picard laws give multiplicativity of
$p$. For an integral test $A$, go to the algebraic closure of its fraction
field. The product of the images is a constant family. By
`eq_fromGround_of_injective`, equality with that family after this
extension implies equality already over $A$. This proves
`IsLoopMap.mul_of_domain`.

The inclusion of the kernel is natural and injective on all tests. Using
the constant presentation `kernelStages Q` and monotonicity of dimension
gives the lower bound. For the upper bound take a monic family over an
integral domain $A$. Its image is defined over $K$. Lift the inverse of
this constant point along $p$ by `IsLoopMap.surjective`, which uses generic
invertibility of $f$. Multiply the original family by the resulting constant
family. The preceding multiplicativity result puts the product in the
kernel. Translation preserves monicity because the two pullbacks of the
translating point are the same and one can cancel in the group. The lifted
family in $Q$ is therefore monic as well. The integral dimension criterion
bounds $\dim A$ by $\dim Q$ and hence gives the upper bound.

# The polar decomposition of a θ-stable Cartan subgroup

Wallach, *Real Reductive Groups I* (1988), Lemma 2.1.5, printed p. 44,
and §§2.3.4 and 2.3.6, printed pp. 57–59, describe the Cartan factors and the
centralizer of a θ-stable Cartan subalgebra. The Lie algebra of `⁰G` in these
coordinates consists of the common kernels of the real character logarithms,
which are linear on exponentials. A maximal compact element belongs to `⁰G`
because all integral powers of the absolute value of each character remain in a
compact subset of the positive reals. The group centralizer is closed by the
ambient multiplication equations.

The positive trace form makes the adjoint of the bracket with `X` the bracket
with `X†`. On a θ-stable nilpotent Lie subalgebra, the brackets with the
self-adjoint and skew-adjoint parts are nilpotent. Their squares have the same
kernel as the original operators by positivity of the trace form. Hence both
operators vanish on the subalgebra.

`cartanSplitSubspace` is the intersection of the Cartan subalgebra, the
self-adjoint subspace and the common kernels of the real character logarithms.
Exponentials of its vectors centralize the Cartan subalgebra by commutativity.
For an element `g` of the Cartan subgroup, θ-stability implies that both `g`
and `g†` commute with the Cartan subalgebra. An element that commutes with
`g†g` commutes with its logarithm, so self-normalization puts `log (g†g)` in the
Cartan subalgebra. The square of the positive factor in the Cartan decomposition
is `g†g`. Its exponential coordinate is therefore `½ log (g†g)`. The compact
factor and `g` belong to `⁰G`, so the positive factor lies there as well.
This identifies the preimage of the Cartan subgroup under the ambient Cartan
homeomorphism with the product of the compact part and `cartanSplitSubspace`.
`exists_cartanSubgroupPolar` gives the resulting homeomorphism.

Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.

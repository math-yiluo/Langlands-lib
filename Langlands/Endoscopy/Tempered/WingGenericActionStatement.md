# The generic action in a split even orthogonal wing

This is a conditional specialization of the comparison in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv 2410.13504v3, Theorem 1.8.1(1), Lemma 6.3.1 and Appendix D.2,
pp. 27–32, 106–107 and 181–182. It uses the connected group and the
standard flag completed by either rational isotropic line in the split
binary plane. The ambient standard degree is $2(m+1)$, with $m>0$.
In these coordinates the Levi consists entirely of paired general linear
blocks. When the last cut is $m$, the split $SO_2$ coordinate is a
$GL_1$ and participates in permutations on the same terms as the others.

## Hypotheses

Fix a chart with the indicated matrix entries and a connected lift acting
by the signed permutation $D$. Use cycle coordinates with the given widths.
The regrouping $β$ must conjugate the action to the given factor actions,
carry the product unipotent axes with their characters, and give product
Haar measure after composition with the inverse chart. These are the
compatibilities used from `BlockRegroupingStatement`. There is no need to
distinguish a residual cycle. The inducing class is presented by one
admissible representation equivalent to the external tensor of admissible
irreducible cycle factors.

`IsGLCycle` supplies the one-block character identities, the normalized
one-block extension and the cyclic descent data, including the signs. The
coefficient-field automorphism is the identity. The hypothesis `paired`
is the transfer equality on pure tensors with coefficient one, for a given
extension on this single inducing class. In particular the identity is
required for all matching product tests. Producing these identities from
endoscopic transfer is a separate input.

## Conclusions and scope

Every cycle width is strictly smaller than the ambient standard degree.
The given operator is the tensor of factor extensions preserving all their
Whittaker functionals. Its linear map is independent of the lift with the
same signed action and the same transfer equality. It fixes all functionals
for the restriction of the ambient Whittaker datum to the Levi.

For any splitting of the induced representation, suppose that in the
generic case both induced Whittaker spaces have finrank one, and that the
two Jacquet values for the same nonzero Levi functional satisfy the
Whittaker equation, with the source value nonzero. Then the induced
self-map fixes the image of each generic summand pointwise.

The statement concerns the connected calculation in Remark D.2.2. It
makes no assertion of conjugation on a disconnected Levi. For instance,
interchanging hyperbolic pairs in split $SO_4$ can take the reflection in
the second pair to a reflection in the first pair, outside the subgroup
$GL_1\times O_2$. One must separately relate any full packet sum to the
connected calculation.

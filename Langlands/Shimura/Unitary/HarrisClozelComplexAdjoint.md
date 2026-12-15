# Conjugate self-duality on the complex-place Lie algebra

`complexPairAction` expresses the complexified Lie action at one complex place as an action of a pair of complex matrix Lie algebras using `lieEquiv`. For a conjugate self-dual cuspidal realization over a totally complex CM field, `complexPairAction_adjoint` gives a linear equivalence intertwining this action with its twist by `twistHarris 1`. The equivalence acts on the full cuspidal realization.

## Origin and argument

The equivalence comes from `exists_conjugateTransposeEquiv` in `CuspidalConjugateTranspose`. On the real Lie algebra at a complex place, inverse transpose differentiates to negative transpose, and CM conjugation acts by entrywise conjugation. The verification projects to each place, using the mixed-coordinate argument of `WeakBaseChangeConjugateDual`. This gives $X\mapsto -X^*$, which corresponds under `lieEquiv` to the action of `twistHarris 1` on the pair $(X,\overline X)$ by `twistHarris_complexification`. The generator formula thus yields intertwining on $1\otimes X$. Complex linearity and tensor induction give it on the whole pair of Lie algebras.

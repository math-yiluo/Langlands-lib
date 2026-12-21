# Two-block models for the mixed extension

In the dual sequence of AGIKMS, Proposition 4.5.2 (printed pp. 94–95),
the operator on the middle term is defined in a model of normalized
induction. The following identifications are derived changes of model for
that comparison. They do not identify the Aubert dual of an induction.

For positive ranks \(m,n\), `MixedOperators.binaryEquiv` takes isomorphisms
of the two twisted factors of \(I(\pi,s)\) with \(P,Q\), in that order.
It applies normalized product induction to the family of those two
isomorphisms and uses
`BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks`
to identify the result with \(P\times Q\). In `binaryZeroEquiv` the
untwisted family is `Classification.twoBlockFactors` and both isomorphisms
are the identity on vectors, by `NormalizedIntertwining.zeroTwistEquiv`.
There is no irreducibility assumption on the middle term or either factor.

`MixedTransition.Extension.changeModels` changes the three representations
of an ordinary nonsplit exact sequence by arbitrary equivariant isomorphisms
\(f,t,h\) from the new models to the old. The new maps are
\(t^{-1}jf\) and \(h^{-1}qt\). Invertibility preserves injectivity and
surjectivity. Pulling the kernel and image back by \(t\) proves exactness.
A retraction \(p\) in the new model would give \(fp t^{-1}\) in the old
model, which proves nonsplitting.

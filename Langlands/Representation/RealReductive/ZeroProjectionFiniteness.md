# Projection off the split centre

Let the linear real reductive group be of inner type. The product decomposition
of `ZeroReductiveProjection` gives a projection \(q:G\to{}^0G\). For a function
\(f:G\to\mathbb C\), put \(Ff(g)=f(q(g))\), viewing the value of \(q\) in \(G\).
This operation leaves the restriction to \({}^0G\) unchanged and makes the
function invariant under the split component. The two results here explain
why the scalar asymptotic criteria with a unitary split character can then
be used for the trivial character.

* `IsEnvelopingCenterFiniteFunction.zeroProjection` preserves smoothness and
  finiteness under the enveloping centre. The Lie algebra endomorphism `zeroLieEndomorphism` \(p\)
  obtained by projecting to the Lie algebra of \({}^0G\) and including it back
  has \(X-pX\) central. After complexification `centerMapOfComplement` thus
  gives an endomorphism of the enveloping centre. For a differential action
  \(d\) the central orbit under \(d\circ p\) lies in the original central orbit,
  by the universal property of the enveloping algebra.
  The exponential product identity `mul_exp_eq_mul` shows that \(F\) intertwines
  this new action in real directions with right differentiation. Consequently
  its kernel is stable, first on real generators and then by complex linearity.
  As in `isEnvelopingCenterFiniteFunction_coefficient`, transport the quotient
  action to the range. The image of the finite-dimensional central span gives
  the required finiteness there. Smoothness follows by restriction and extension
  with the trivial character in `ZeroGroupTestFunction`.
* `IsKBifiniteFunction.zeroProjection` preserves compact bifiniteness because
  the projection fixes both compact factors and the translate span therefore
  maps onto the new translate span.
